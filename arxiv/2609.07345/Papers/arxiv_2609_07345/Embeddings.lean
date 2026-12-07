module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmueller, Daniel Kirchner,
   "Monadic Second-Order Logic in HOL: Deep and Shallow with Automated Faithfulness (Extended
   Preprint)", arXiv:2609.07345 (v3), https://arxiv.org/abs/2609.07345. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07345.Preliminaries

/-!
# Three Embeddings of Monadic Second-Order Logic in HOL

This module formalizes the three embeddings of monadic second-order logic (MSO) developed side by
side in `arXiv:2609.07345v3`:
1. The **deep embedding** (`Formula`, `RelativeTruthD`, `ValD`, `ValD'`), representing MSO formulas
   as an inductive datatype with an explicit two-sorted satisfaction relation.
2. The **maximal-shallow embedding** (`ShallowForm`, `RelativeTruthS`, `ValS`, `ValS'`), lifting
   every MSO primitive to a HOL function abstracted over interpretation $I$, domains $D, E$, and
   assignments $g, G$.
3. The **minimal-shallow embedding** (`MinS`, `atmM`, `prdM`, `negM`, `andM`, `exM`, `exM2`,
   `ValM`), fixing the interpretation and assignments as locale parameters and collapsing the
   formula type to `Prop` with native HOL binders over the variable namespaces `FoVar` and `SoVar`.

## Main declarations

- `Papers.arxiv_2609_07345.Formula`: deep MSO syntax datatype $\mathcal{F}$ with constructors
  `atmD`, `prdD`, `negD`, `andD`, `exD`, `exD2` and derived connectives `orD`, `impD`, `iffD`,
  `allD`, `allD2`.
- `Papers.arxiv_2609_07345.RelativeTruthD`, `Papers.arxiv_2609_07345.RelativeTruthD'`:
  general and full-domain satisfaction relations for deep MSO formulas.
- `Papers.arxiv_2609_07345.ValD`, `Papers.arxiv_2609_07345.ValD'`: general (Henkin-style) and
  standard (full-domain) deep MSO validity, with inclusion theorem `valD_imp_valD'` (`Val`).
- `Papers.arxiv_2609_07345.ShallowForm`: maximal-shallow formula type $\sigma$ with primitives
  `atmS`, `prdS`, `negS`, `andS`, `exS`, `exS2`, derived connectives `orS`, `impS`, `iffS`,
  `allS`, `allS2`, satisfaction `RelativeTruthS`, validities `ValS`, `ValS'`, and inclusion
  `valS_imp_valS'` (`Val_s`).
- `Papers.arxiv_2609_07345.MinS`: locale structure fixing $(II, gg, GG)$ for the minimal-shallow
  embedding, with primitives `atmM`, `prdM`, `negM`, `andM`, `exM`, `exM2`, derived connectives
  `orM`, `impM`, `iffM`, `allM`, `allM2`, and validity `ValM`.

## Source correspondence

- `sec:mso`, `eq:syntax` (`MSOinHOL_paper.tex:247-293`): MSO syntax and truth in a model.
- `sec:deep`, `fig:MSOinHOL_deep.thy` (`MSOinHOL_paper.tex:321-352`): deep embedding datatype
  $\mathcal{F}$, derived connectives (`OrD`, `ImpD`, `IffD`, `AllD`, `AllD2`), `RelativeTruthD`,
  `ValD`, `ValD'`, and inclusion `Val` (`MSOinHOL_paper.tex:645`).
- `sec:maxshallow`, `fig:MSOinHOL_shallow.thy` (`MSOinHOL_paper.tex:354-376`): maximal shallow
  embedding $\sigma$, primitives, derived connectives, `RelTruthS`, `ValS`, `ValS'`, `Val_s`.
- `sec:minshallow`, `fig:MSOinHOL_shallow_minimal_locale.thy`, `fig:MSOinHOL_shallow_minimal.thy`
  (`MSOinHOL_paper.tex:379-437, 1031-1034`): locale `MinS` packaging the minimal shallow embedding.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

/-! ## 1. Deep embedding (`MSOinHOL_deep.thy`) -/

/-- Inductive datatype $\mathcal{F}$ of deep monadic second-order formulas (`eq:syntax`). -/
inductive Formula : Type where
  /-- Relational atom $r^d(x, y)$ (`AtmD`). -/
  | atmD (r : RelSym) (x y : FoVar) : Formula
  /-- Monadic predication atom $X^d(x)$ (`PrdD`). -/
  | prdD (X : SoVar) (x : FoVar) : Formula
  /-- Propositional negation $\neg^d \varphi$ (`NegD`). -/
  | negD (φ : Formula) : Formula
  /-- Propositional conjunction $\varphi \wedge^d \psi$ (`AndD`). -/
  | andD (φ ψ : Formula) : Formula
  /-- First-order existential quantifier $\exists^d x.\,\varphi$ (`ExD`). -/
  | exD (x : FoVar) (φ : Formula) : Formula
  /-- Monadic second-order existential quantifier $\exists^d_2 X.\,\varphi$ (`ExD2`). -/
  | exD2 (X : SoVar) (φ : Formula) : Formula
  deriving DecidableEq, Repr

namespace Formula

/-- Deep disjunction $\varphi \vee^d \psi := \neg^d (\neg^d \varphi \wedge^d \neg^d \psi)$
(`OrD`). -/
def orD (φ ψ : Formula) : Formula :=
  negD (andD (negD φ) (negD ψ))

theorem orD_def (φ ψ : Formula) :
    orD φ ψ = negD (andD (negD φ) (negD ψ)) := rfl

/-- Deep implication $\varphi \supset^d \psi := \neg^d \varphi \vee^d \psi$ (`ImpD`). -/
def impD (φ ψ : Formula) : Formula :=
  orD (negD φ) ψ

theorem impD_def (φ ψ : Formula) :
    impD φ ψ = orD (negD φ) ψ := rfl

/-- Deep biconditional
$\varphi \leftrightarrow^d \psi := (\varphi \supset^d \psi) \wedge^d (\psi \supset^d \varphi)$
(`IffD`). -/
def iffD (φ ψ : Formula) : Formula :=
  andD (impD φ ψ) (impD ψ φ)

theorem iffD_def (φ ψ : Formula) :
    iffD φ ψ = andD (impD φ ψ) (impD ψ φ) := rfl

/-- Deep first-order universal quantifier
$\forall^d x.\,\varphi := \neg^d (\exists^d x.\,\neg^d \varphi)$ (`AllD`). -/
def allD (x : FoVar) (φ : Formula) : Formula :=
  negD (exD x (negD φ))

theorem allD_def (x : FoVar) (φ : Formula) :
    allD x φ = negD (exD x (negD φ)) := rfl

/-- Deep second-order universal quantifier
$\forall^d_2 X.\,\varphi := \neg^d (\exists^d_2 X.\,\neg^d \varphi)$ (`AllD2`). -/
def allD2 (X : SoVar) (φ : Formula) : Formula :=
  negD (exD2 X (negD φ))

theorem allD2_def (X : SoVar) (φ : Formula) :
    allD2 X φ = negD (exD2 X (negD φ)) := rfl

end Formula

section DeepSemantics

variable {D : Type u}

/-- Relative truth $\langle I, D, E \rangle, g, G \models^d \varphi$ of a deep MSO formula
$\varphi$ in a model with interpretation $I$, first-order domain `domD`, second-order domain
`domE`, first-order assignment $g$, and second-order assignment $G$. -/
def RelativeTruthD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) : Formula → Prop
  | .atmD r x y => I r (g x) (g y)
  | .prdD X x => G X (g x)
  | .negD φ => ¬ RelativeTruthD I domD domE g G φ
  | .andD φ ψ => RelativeTruthD I domD domE g G φ ∧ RelativeTruthD I domD domE g G ψ
  | .exD x φ => ∃ d, domD d ∧ RelativeTruthD I domD domE (foUpdate g x d) G φ
  | .exD2 X φ => ∃ S, domE S ∧ RelativeTruthD I domD domE g (soUpdate G X S) φ

@[simp, grind =]
theorem relativeTruthD_atmD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (r : RelSym) (x y : FoVar) :
    RelativeTruthD I domD domE g G (.atmD r x y) ↔ I r (g x) (g y) := Iff.rfl

@[simp, grind =]
theorem relativeTruthD_prdD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (X : SoVar) (x : FoVar) :
    RelativeTruthD I domD domE g G (.prdD X x) ↔ G X (g x) := Iff.rfl

@[simp, grind =]
theorem relativeTruthD_negD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) :
    RelativeTruthD I domD domE g G (.negD φ) ↔ ¬ RelativeTruthD I domD domE g G φ := Iff.rfl

@[simp, grind =]
theorem relativeTruthD_andD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ ψ : Formula) :
    RelativeTruthD I domD domE g G (.andD φ ψ) ↔
      RelativeTruthD I domD domE g G φ ∧ RelativeTruthD I domD domE g G ψ := Iff.rfl

@[simp, grind =]
theorem relativeTruthD_exD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (x : FoVar) (φ : Formula) :
    RelativeTruthD I domD domE g G (.exD x φ) ↔
      ∃ d, domD d ∧ RelativeTruthD I domD domE (foUpdate g x d) G φ := Iff.rfl

@[simp, grind =]
theorem relativeTruthD_exD2 (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (X : SoVar) (φ : Formula) :
    RelativeTruthD I domD domE g G (.exD2 X φ) ↔
      ∃ S, domE S ∧ RelativeTruthD I domD domE g (soUpdate G X S) φ := Iff.rfl

@[simp, grind =]
theorem relativeTruthD_orD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ ψ : Formula) :
    RelativeTruthD I domD domE g G (Formula.orD φ ψ) ↔
      RelativeTruthD I domD domE g G φ ∨ RelativeTruthD I domD domE g G ψ := by
  simp [Formula.orD, ← or_iff_not_imp_left]

@[simp, grind =]
theorem relativeTruthD_impD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ ψ : Formula) :
    RelativeTruthD I domD domE g G (Formula.impD φ ψ) ↔
      (RelativeTruthD I domD domE g G φ → RelativeTruthD I domD domE g G ψ) := by
  classical
  simp [Formula.impD, imp_iff_not_or]

@[simp, grind =]
theorem relativeTruthD_iffD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ ψ : Formula) :
    RelativeTruthD I domD domE g G (Formula.iffD φ ψ) ↔
      (RelativeTruthD I domD domE g G φ ↔ RelativeTruthD I domD domE g G ψ) := by
  simp [Formula.iffD, iff_iff_implies_and_implies]

@[simp, grind =]
theorem relativeTruthD_allD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (x : FoVar) (φ : Formula) :
    RelativeTruthD I domD domE g G (Formula.allD x φ) ↔
      ∀ d, domD d → RelativeTruthD I domD domE (foUpdate g x d) G φ := by
  simp [Formula.allD]

@[simp, grind =]
theorem relativeTruthD_allD2 (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (X : SoVar) (φ : Formula) :
    RelativeTruthD I domD domE g G (Formula.allD2 X φ) ↔
      ∀ S, domE S → RelativeTruthD I domD domE g (soUpdate G X S) φ := by
  simp [Formula.allD2]

/-- Standard (full-domain) relative truth $\langle I, \mathrm{Univ}, \mathrm{Univ} \rangle, g, G
\models^{d'} \varphi$, fixing both domains to `UnivPred`. -/
def RelativeTruthD' (I : Interp D) (g : FoAssign D) (G : SoAssign D) (φ : Formula) : Prop :=
  RelativeTruthD I UnivPred UnivPred g G φ

theorem relativeTruthD'_def (I : Interp D) (g : FoAssign D) (G : SoAssign D) (φ : Formula) :
    RelativeTruthD' I g G φ = RelativeTruthD I UnivPred UnivPred g G φ := rfl

@[simp, grind =]
theorem relativeTruthD'_iff (I : Interp D) (g : FoAssign D) (G : SoAssign D) (φ : Formula) :
    RelativeTruthD' I g G φ ↔ RelativeTruthD I UnivPred UnivPred g G φ := Iff.rfl

/-- General (Henkin-style) deep validity $\models^d \varphi$ (`ValD`) over individual carrier $D$:
holds in every model $\langle I, D_{\mathrm{dom}}, E_{\mathrm{dom}} \rangle$ and under every pair of
domain-respecting assignments $g$ into $D_{\mathrm{dom}}$ and $G$ into $E_{\mathrm{dom}}$. -/
def ValD (D : Type u) (φ : Formula) : Prop :=
  ∀ (I : Interp D) (domD : FoDom D) (domE : SoDom D) (g : FoAssign D) (G : SoAssign D),
    IntoPred g domD → IntoPred G domE → RelativeTruthD I domD domE g G φ

theorem valD_def (D : Type u) (φ : Formula) :
    ValD D φ =
      (∀ (I : Interp D) (domD : FoDom D) (domE : SoDom D) (g : FoAssign D) (G : SoAssign D),
        IntoPred g domD → IntoPred G domE → RelativeTruthD I domD domE g G φ) := rfl

/-- Standard (full-domain) deep validity $\models^{d'} \varphi$ (`ValD'`) over individual carrier
$D$: holds under every interpretation $I$ and assignments $g, G$ when $D_{\mathrm{dom}} =
\mathrm{Univ}$ and $E_{\mathrm{dom}} = \mathrm{Univ}$. -/
def ValD' (D : Type u) (φ : Formula) : Prop :=
  ∀ (I : Interp D) (g : FoAssign D) (G : SoAssign D),
    RelativeTruthD I UnivPred UnivPred g G φ

theorem valD'_def (D : Type u) (φ : Formula) :
    ValD' D φ =
      (∀ (I : Interp D) (g : FoAssign D) (G : SoAssign D),
        RelativeTruthD I UnivPred UnivPred g G φ) := rfl

/-- Inclusion lemma `Val` (`sec:deep` and `sec:surj`): general (Henkin-style) deep validity
$\models^d \varphi$ implies standard (full-domain) deep validity $\models^{d'} \varphi$. -/
theorem valD_imp_valD' {φ : Formula} (h : ValD D φ) : ValD' D φ :=
  fun I g G ↦ h I UnivPred UnivPred g G (intoPred_univPred g) (intoPred_univPred G)

end DeepSemantics

/-! ## 2. Maximal shallow embedding (`MSOinHOL_shallow.thy`) -/

/-- Formula type $\sigma := \mathcal{I} \Rightarrow \mathcal{D} \Rightarrow \mathcal{P} \Rightarrow
\mathcal{E} \Rightarrow \mathcal{G} \Rightarrow \mathit{bool}$ of the maximal-shallow embedding. -/
abbrev ShallowForm (D : Type u) : Type u :=
  Interp D → FoDom D → SoDom D → FoAssign D → SoAssign D → Prop

section MaxShallow

variable {D : Type u}

/-- Maximal-shallow relational atom $r^s(x, y)$ (`AtmS`). -/
def atmS (r : RelSym) (x y : FoVar) : ShallowForm D :=
  fun I _ _ g _ ↦ I r (g x) (g y)

@[simp, grind =]
theorem atmS_apply (r : RelSym) (x y : FoVar) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    atmS r x y I domD domE g G ↔ I r (g x) (g y) := Iff.rfl

/-- Maximal-shallow monadic predication atom $X^s(x)$ (`PrdS`). -/
def prdS (X : SoVar) (x : FoVar) : ShallowForm D :=
  fun _ _ _ g G ↦ G X (g x)

@[simp, grind =]
theorem prdS_apply (X : SoVar) (x : FoVar) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    prdS X x I domD domE g G ↔ G X (g x) := Iff.rfl

/-- Maximal-shallow negation $\neg^s \varphi$ (`NegS`). -/
def negS (φ : ShallowForm D) : ShallowForm D :=
  fun I domD domE g G ↦ ¬ φ I domD domE g G

@[simp, grind =]
theorem negS_apply (φ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    negS φ I domD domE g G ↔ ¬ φ I domD domE g G := Iff.rfl

/-- Maximal-shallow conjunction $\varphi \wedge^s \psi$ (`AndS`). -/
def andS (φ ψ : ShallowForm D) : ShallowForm D :=
  fun I domD domE g G ↦ φ I domD domE g G ∧ ψ I domD domE g G

@[simp, grind =]
theorem andS_apply (φ ψ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    andS φ ψ I domD domE g G ↔ φ I domD domE g G ∧ ψ I domD domE g G := Iff.rfl

/-- Maximal-shallow first-order existential quantifier $\exists^s x.\,\varphi$ (`ExS`). -/
def exS (x : FoVar) (φ : ShallowForm D) : ShallowForm D :=
  fun I domD domE g G ↦ ∃ d, domD d ∧ φ I domD domE (foUpdate g x d) G

@[simp, grind =]
theorem exS_apply (x : FoVar) (φ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    exS x φ I domD domE g G ↔ ∃ d, domD d ∧ φ I domD domE (foUpdate g x d) G := Iff.rfl

/-- Maximal-shallow second-order existential quantifier $\exists^s_2 X.\,\varphi$ (`ExS2`). -/
def exS2 (X : SoVar) (φ : ShallowForm D) : ShallowForm D :=
  fun I domD domE g G ↦ ∃ S, domE S ∧ φ I domD domE g (soUpdate G X S)

@[simp, grind =]
theorem exS2_apply (X : SoVar) (φ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    exS2 X φ I domD domE g G ↔ ∃ S, domE S ∧ φ I domD domE g (soUpdate G X S) := Iff.rfl

/-- Maximal-shallow disjunction $\varphi \vee^s \psi$ (`OrS`). -/
def orS (φ ψ : ShallowForm D) : ShallowForm D :=
  negS (andS (negS φ) (negS ψ))

@[simp, grind =]
theorem orS_apply (φ ψ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    orS φ ψ I domD domE g G ↔ φ I domD domE g G ∨ ψ I domD domE g G := by
  simp [orS, ← or_iff_not_imp_left]

/-- Maximal-shallow implication $\varphi \supset^s \psi := \neg^s \varphi \vee^s \psi$ (`ImpS`). -/
def impS (φ ψ : ShallowForm D) : ShallowForm D :=
  orS (negS φ) ψ

@[simp, grind =]
theorem impS_apply (φ ψ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    impS φ ψ I domD domE g G ↔ (φ I domD domE g G → ψ I domD domE g G) := by
  classical
  simp [impS, imp_iff_not_or]

/-- Maximal-shallow biconditional $\varphi \leftrightarrow^s \psi$ (`IffS`). -/
def iffS (φ ψ : ShallowForm D) : ShallowForm D :=
  andS (impS φ ψ) (impS ψ φ)

@[simp, grind =]
theorem iffS_apply (φ ψ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    iffS φ ψ I domD domE g G ↔ (φ I domD domE g G ↔ ψ I domD domE g G) := by
  simp [iffS, iff_iff_implies_and_implies]

/-- Maximal-shallow first-order universal quantifier $\forall^s x.\,\varphi$ (`AllS`). -/
def allS (x : FoVar) (φ : ShallowForm D) : ShallowForm D :=
  negS (exS x (negS φ))

@[simp, grind =]
theorem allS_apply (x : FoVar) (φ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    allS x φ I domD domE g G ↔ ∀ d, domD d → φ I domD domE (foUpdate g x d) G := by
  simp [allS]

/-- Maximal-shallow second-order universal quantifier $\forall^s_2 X.\,\varphi$ (`AllS2`). -/
def allS2 (X : SoVar) (φ : ShallowForm D) : ShallowForm D :=
  negS (exS2 X (negS φ))

@[simp, grind =]
theorem allS2_apply (X : SoVar) (φ : ShallowForm D) (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    allS2 X φ I domD domE g G ↔ ∀ S, domE S → φ I domD domE g (soUpdate G X S) := by
  simp [allS2]

/-- Relative truth in the maximal-shallow embedding `RelTruthS`: function application to
$(I, D_{\mathrm{dom}}, E_{\mathrm{dom}}, g, G)$. -/
def RelativeTruthS (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : ShallowForm D) : Prop :=
  φ I domD domE g G

@[simp, grind =]
theorem relativeTruthS_iff (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : ShallowForm D) :
    RelativeTruthS I domD domE g G φ ↔ φ I domD domE g G := Iff.rfl

/-- General (Henkin-style) maximal-shallow validity $\models^s \varphi$ (`ValS`). -/
def ValS (D : Type u) (φ : ShallowForm D) : Prop :=
  ∀ (I : Interp D) (domD : FoDom D) (domE : SoDom D) (g : FoAssign D) (G : SoAssign D),
    IntoPred g domD → IntoPred G domE → RelativeTruthS I domD domE g G φ

theorem valS_def (D : Type u) (φ : ShallowForm D) :
    ValS D φ =
      (∀ (I : Interp D) (domD : FoDom D) (domE : SoDom D) (g : FoAssign D) (G : SoAssign D),
        IntoPred g domD → IntoPred G domE → RelativeTruthS I domD domE g G φ) := rfl

/-- Standard (full-domain) maximal-shallow validity $\models^{s'} \varphi$ (`ValS'`). -/
def ValS' (D : Type u) (φ : ShallowForm D) : Prop :=
  ∀ (I : Interp D) (g : FoAssign D) (G : SoAssign D),
    RelativeTruthS I UnivPred UnivPred g G φ

theorem valS'_def (D : Type u) (φ : ShallowForm D) :
    ValS' D φ =
      (∀ (I : Interp D) (g : FoAssign D) (G : SoAssign D),
        RelativeTruthS I UnivPred UnivPred g G φ) := rfl

/-- Lemma `Val_s` (`MSOinHOL_shallow.thy`): general maximal-shallow validity $\models^s \varphi$
implies standard maximal-shallow validity $\models^{s'} \varphi$. -/
theorem valS_imp_valS' {φ : ShallowForm D} (h : ValS D φ) : ValS' D φ :=
  fun I g G ↦ h I UnivPred UnivPred g G (intoPred_univPred g) (intoPred_univPred G)

end MaxShallow

/-! ## 3. Minimal shallow embedding (`MSOinHOL_shallow_minimal_locale.thy`) -/

/-- The locale `MinS` packaging the minimal-shallow embedding parameters: an interpretation `II`,
a first-order assignment `gg`, and a second-order assignment `GG`. -/
@[ext]
structure MinS (D : Type u) where
  /-- Fixed relation interpretation $II$. -/
  II : Interp D
  /-- Fixed first-order assignment $gg$. -/
  gg : FoAssign D
  /-- Fixed second-order assignment $GG$. -/
  GG : SoAssign D

section MinShallow

variable {D : Type u}

/-- Minimal-shallow relational atom $r^m(x, y) := II(r)(gg(x), gg(y))$ (`AtmM`). -/
def atmM (II : Interp D) (gg : FoAssign D) (r : RelSym) (x y : FoVar) : Prop :=
  II r (gg x) (gg y)

@[simp, grind =]
theorem atmM_iff (II : Interp D) (gg : FoAssign D) (r : RelSym) (x y : FoVar) :
    atmM II gg r x y ↔ II r (gg x) (gg y) := Iff.rfl

/-- Minimal-shallow monadic predication atom $X^m(x) := (GG\,X)(gg\,x)$ (`PrdM`). -/
def prdM (gg : FoAssign D) (GG : SoAssign D) (X : SoVar) (x : FoVar) : Prop :=
  GG X (gg x)

@[simp, grind =]
theorem prdM_iff (gg : FoAssign D) (GG : SoAssign D) (X : SoVar) (x : FoVar) :
    prdM gg GG X x ↔ GG X (gg x) := Iff.rfl

/-- Minimal-shallow negation $\neg^m P := \neg P$ (`NegM`). -/
def negM (P : Prop) : Prop :=
  ¬ P

@[simp, grind =]
theorem negM_iff (P : Prop) :
    negM P ↔ ¬ P := Iff.rfl

/-- Minimal-shallow conjunction $P \wedge^m Q := P \wedge Q$ (`AndM`). -/
def andM (P Q : Prop) : Prop :=
  P ∧ Q

@[simp, grind =]
theorem andM_iff (P Q : Prop) :
    andM P Q ↔ P ∧ Q := Iff.rfl

/-- Minimal-shallow first-order existential binder $\exists^m x.\,\Phi(x)$ over the variable
namespace $V = \mathtt{FoVar}$ (`ExM`). -/
def exM (Φ : FoVar → Prop) : Prop :=
  ∃ x : FoVar, Φ x

@[simp, grind =]
theorem exM_iff (Φ : FoVar → Prop) :
    exM Φ ↔ ∃ x : FoVar, Φ x := Iff.rfl

/-- Minimal-shallow second-order existential binder $\exists^m_2 X.\,\Phi(X)$ over the variable
namespace $V_2 = \mathtt{SoVar}$ (`ExM2`). -/
def exM2 (Φ : SoVar → Prop) : Prop :=
  ∃ X : SoVar, Φ X

@[simp, grind =]
theorem exM2_iff (Φ : SoVar → Prop) :
    exM2 Φ ↔ ∃ X : SoVar, Φ X := Iff.rfl

/-- Minimal-shallow disjunction $P \vee^m Q$ (`OrM`). -/
def orM (P Q : Prop) : Prop :=
  negM (andM (negM P) (negM Q))

theorem orM_def (P Q : Prop) :
    orM P Q = negM (andM (negM P) (negM Q)) := rfl

@[simp, grind =]
theorem orM_iff (P Q : Prop) :
    orM P Q ↔ P ∨ Q := by
  simp [orM, ← or_iff_not_imp_left]

/-- Minimal-shallow implication $P \supset^m Q := \neg^m P \vee^m Q$ (`ImpM`). -/
def impM (P Q : Prop) : Prop :=
  orM (negM P) Q

theorem impM_def (P Q : Prop) :
    impM P Q = orM (negM P) Q := rfl

@[simp, grind =]
theorem impM_iff (P Q : Prop) :
    impM P Q ↔ (P → Q) := by
  classical
  simp [impM, imp_iff_not_or]

/-- Minimal-shallow biconditional $P \leftrightarrow^m Q$ (`IffM`). -/
def iffM (P Q : Prop) : Prop :=
  andM (impM P Q) (impM Q P)

theorem iffM_def (P Q : Prop) :
    iffM P Q = andM (impM P Q) (impM Q P) := rfl

@[simp, grind =]
theorem iffM_iff (P Q : Prop) :
    iffM P Q ↔ (P ↔ Q) := by
  simp [iffM, iff_iff_implies_and_implies]

/-- Minimal-shallow first-order universal binder $\forall^m d.\,\Phi(d) := \forall d.\,\Phi(d)$
over $V$ (`AllM`). -/
def allM (Φ : FoVar → Prop) : Prop :=
  ∀ x : FoVar, Φ x

theorem allM_def (Φ : FoVar → Prop) :
    allM Φ = ∀ x : FoVar, Φ x := rfl

@[simp, grind =]
theorem allM_iff (Φ : FoVar → Prop) :
    allM Φ ↔ ∀ x : FoVar, Φ x := Iff.rfl

/-- Minimal-shallow second-order universal binder $\forall^m_2 D.\,\Phi(D) := \forall D.\,\Phi(D)$
over $V_2$ (`AllM2`). -/
def allM2 (Φ : SoVar → Prop) : Prop :=
  ∀ X : SoVar, Φ X

theorem allM2_def (Φ : SoVar → Prop) :
    allM2 Φ = ∀ X : SoVar, Φ X := rfl

@[simp, grind =]
theorem allM2_iff (Φ : SoVar → Prop) :
    allM2 Φ ↔ ∀ X : SoVar, Φ X := Iff.rfl

/-- Minimal-shallow validity $\models^m P$ (`ValM`): the identity on `Prop`. -/
def ValM (P : Prop) : Prop :=
  P

theorem valM_def (P : Prop) :
    ValM P = P := rfl

@[simp, grind =]
theorem valM_iff (P : Prop) :
    ValM P ↔ P := Iff.rfl

end MinShallow

end Papers.arxiv_2609_07345
end
