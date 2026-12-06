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
public import Papers.arxiv_2604_18526.TwistEndo

/-!
# Six-Valued First-Order Structures and Semantics for $QLET_F^+$

This module formalizes first-order $QLET_F^+$ structures (`QStruct`), their equivalent triple
presentation `(P_+, P_-, P_\circ)` (`QTripleStruct`, `qStructEquivTripleStruct`), the bridge to
Mathlib's `FirstOrder.Language.Structure` (`QStruct.toMathlibStructure`), diagram-language
expansions (`QStruct.expandDiagram`), constant overrides (`QStruct.withConst`), reducts
(`QStruct.reduct`), substitutional six-valued valuations (`diagramVal`), semantic consequence
($\models_{QF}^6$, `SixValEntailsOn`, `SixValEntails`), and complete-endomorphism functoriality
(`QStruct.mapTwistEndo`).

## Main declarations

- `QStruct`, `QStruct.toMathlibStructure`: first-order structures over `TwistVal`.
- `QTripleStruct`, `qStructEquivTripleStruct`: triple `(posExt, negExt, conExt)` presentation.
- `QStruct.expandDiagram`, `QStruct.withConst`, `QStruct.reduct`: diagram and reduct structures.
- `diagramVal`, `QStruct.Models`, `SixValEntailsOn`, `SixValEntails`: six-valued semantics.
- `QStruct.mapTwistEndo`, `diagramVal_mapTwistEndo`: endomorphism functoriality for replacement.

## Source correspondence

`QLETF+.tex`:
- **Section 4.2** (lines 1840–2072):
  - **Definition 4.3**: `QStruct`.
  - **Proposition 4.4**: `QStruct.posExt`, `QStruct.negExt`, `QStruct.conExt`,
    `QTripleStruct`, `qStructEquivTripleStruct`.
  - **Definition 4.5–4.6**: `QStruct.expandDiagram`, `diagramVal`, `QStruct.Models`,
    `SixValEntails`.
- **Section 4.3** (Theorem 4.13, substitution/override lemmas) and **Section 5**
  (`QStruct.mapTwistEndo` for replacement).
-/

universe u v w u' v' w'

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

/-! ### 1. First-Order Structures (`QStruct`) and Triple Presentation (`QTripleStruct`) -/

/-- A first-order $QLET_F^+$-structure over `L : FirstOrder.Language.{u, v}` with nonempty domain
`Domain : Type w`, interpreting constants into `Domain` and `n`-ary predicates into `TwistVal`. -/
@[ext] structure QStruct (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- Underlying nonempty domain of individuals. -/
  Domain : Type w
  /-- Witness that the domain is nonempty. -/
  [nonempty : Nonempty Domain]
  /-- Interpretation of individual constants `L.Constants`. -/
  interpConst : L.Constants → Domain
  /-- Six-valued twist interpretation of `n`-ary relation symbols. -/
  interpRel : ∀ {n : ℕ}, L.Relations n → (Fin n → Domain) → TwistVal

/-- The domain of a `QStruct` is nonempty. -/
instance QStruct.instNonemptyDomain {L : Language.{u, v}} (S : QStruct.{u, v, w} L) :
    Nonempty S.Domain := S.nonempty

namespace QStruct
section Basics
variable {L : Language.{u, v}} (S : QStruct.{u, v, w} L)

/-- Canonical Mathlib `FirstOrder.Language.Structure` induced by `S`, interpreting constants via
`S.interpConst` and predicates by their positive extension (`(S.interpRel P xs).IsDesignated`). -/
@[expose, instance_reducible] noncomputable def toMathlibStructure : L.Structure S.Domain where
  funMap {n} f _ := match n, f with
    | 0, c => S.interpConst c
    | _ + 1, _ => Classical.arbitrary S.Domain
  RelMap P xs := (S.interpRel P xs).IsDesignated

@[simp] theorem toMathlibStructure_funMap_const (c : L.Constants) (xs : Fin 0 → S.Domain) :
    @Language.Structure.funMap L S.Domain S.toMathlibStructure 0 c xs = S.interpConst c := rfl

@[simp] theorem toMathlibStructure_relMap {n : ℕ} (P : L.Relations n) (xs : Fin n → S.Domain) :
    @Language.Structure.RelMap L S.Domain S.toMathlibStructure n P xs ↔
      (S.interpRel P xs).IsDesignated := Iff.rfl

/-- Positive extension `P_+` of relation symbol `P` in `S`. -/
@[expose] def posExt {n : ℕ} (P : L.Relations n) : Set (Fin n → S.Domain) :=
  {xs | (S.interpRel P xs).pos = true}

/-- Negative anti-extension `P_-` of relation symbol `P` in `S`. -/
@[expose] def negExt {n : ℕ} (P : L.Relations n) : Set (Fin n → S.Domain) :=
  {xs | (S.interpRel P xs).neg = true}

/-- Classicality/reliability extension `P_\circ` of relation symbol `P` in `S`. -/
@[expose] def conExt {n : ℕ} (P : L.Relations n) : Set (Fin n → S.Domain) :=
  {xs | (S.interpRel P xs).rel = true}

@[simp] theorem mem_posExt_iff {n : ℕ} (P : L.Relations n) (xs : Fin n → S.Domain) :
    xs ∈ S.posExt P ↔ (S.interpRel P xs).pos = true := Iff.rfl

@[simp] theorem mem_negExt_iff {n : ℕ} (P : L.Relations n) (xs : Fin n → S.Domain) :
    xs ∈ S.negExt P ↔ (S.interpRel P xs).neg = true := Iff.rfl

@[simp] theorem mem_conExt_iff {n : ℕ} (P : L.Relations n) (xs : Fin n → S.Domain) :
    xs ∈ S.conExt P ↔ (S.interpRel P xs).rel = true := Iff.rfl

/-- Explicit description of `posExt` in terms of the six values `{valT, valT0, valB}`. -/
theorem posExt_eq_setOf_mem {n : ℕ} (P : L.Relations n) :
    S.posExt P = {xs | S.interpRel P xs = TwistVal.valT ∨ S.interpRel P xs = TwistVal.valT0 ∨
      S.interpRel P xs = TwistVal.valB} := by
  ext xs; exact TwistVal.isDesignated_iff_eq (S.interpRel P xs)

/-- Explicit description of `negExt` in terms of the six values `{valF, valF0, valB}`. -/
theorem negExt_eq_setOf_mem {n : ℕ} (P : L.Relations n) :
    S.negExt P = {xs | S.interpRel P xs = TwistVal.valF ∨ S.interpRel P xs = TwistVal.valF0 ∨
      S.interpRel P xs = TwistVal.valB} := by
  ext xs; simp only [mem_negExt_iff, Set.mem_ofPred_eq]
  rcases TwistVal.cases_six (S.interpRel P xs) with h | h | h | h | h | h <;> rw [h] <;> decide

/-- Explicit description of `conExt` in terms of the six values `{valT, valF}`. -/
theorem conExt_eq_setOf_mem {n : ℕ} (P : L.Relations n) :
    S.conExt P = {xs | S.interpRel P xs = TwistVal.valT ∨ S.interpRel P xs = TwistVal.valF} := by
  ext xs; simp only [mem_conExt_iff, Set.mem_ofPred_eq]
  rcases TwistVal.cases_six (S.interpRel P xs) with h | h | h | h | h | h <;> rw [h] <;> decide

/-- Coherence condition: on `S.conExt P`, membership in `S.posExt P` holds iff membership in
`S.negExt P` fails. -/
theorem mem_posExt_iff_notMem_negExt_of_mem_conExt {n : ℕ} {P : L.Relations n}
    {xs : Fin n → S.Domain} (h : xs ∈ S.conExt P) :
    xs ∈ S.posExt P ↔ xs ∉ S.negExt P := by
  have hnb := TwistVal.not_both_zero_one_of_rel h
  simp only [mem_posExt_iff, mem_negExt_iff]
  exact ⟨fun hp hn ↦ hnb.2 ⟨hp, hn⟩, fun hne ↦ hnb.1.resolve_right hne⟩

end Basics
end QStruct

/-- Alternative presentation of a $QLET_F^+$-structure assigning to each `n`-ary predicate `P`
a triple `(posExt, negExt, conExt)` satisfying `conExt P xs → (posExt P xs ↔ ¬negExt P xs)`. -/
@[ext] structure QTripleStruct (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- Underlying nonempty domain of individuals. -/
  Domain : Type w
  /-- Witness that the domain is nonempty. -/
  [nonempty : Nonempty Domain]
  /-- Interpretation of individual constants `L.Constants`. -/
  interpConst : L.Constants → Domain
  /-- Positive extension `P_+`. -/
  posExt : ∀ {n : ℕ}, L.Relations n → Set (Fin n → Domain)
  /-- Negative anti-extension `P_-`. -/
  negExt : ∀ {n : ℕ}, L.Relations n → Set (Fin n → Domain)
  /-- Reliability extension `P_\circ`. -/
  conExt : ∀ {n : ℕ}, L.Relations n → Set (Fin n → Domain)
  /-- Coherence condition forbidding `(1, 1, 1)` and `(0, 0, 1)`. -/
  con_iff : ∀ {n} (P : L.Relations n) (xs : Fin n → Domain),
    xs ∈ conExt P → (xs ∈ posExt P ↔ xs ∉ negExt P)

/-- The domain of a `QTripleStruct` is nonempty. -/
instance QTripleStruct.instNonemptyDomain {L : Language.{u, v}} (T : QTripleStruct.{u, v, w} L) :
    Nonempty T.Domain := T.nonempty

/-- Snapshot validity lemma for Boolean decisions built from `QTripleStruct` coherence. -/
theorem isSnapshot_decide {p n r : Prop} [Decidable p] [Decidable n] [Decidable r]
    (h : r → (p ↔ ¬n)) : IsSnapshot (decide p, decide n, decide r) := by
  rw [isSnapshot_iff]
  refine ⟨fun hr ↦ ?_, fun ⟨hp, hn, hr⟩ ↦ ?_⟩
  · have hpn := h (decide_eq_true_eq.mp hr)
    by_cases hp' : p
    · exact .inl (decide_eq_true_eq.mpr hp')
    · exact .inr (decide_eq_true_eq.mpr (Classical.byContradiction fun hnn ↦ hp' (hpn.mpr hnn)))
  · exact (h (decide_eq_true_eq.mp hr)).mp (decide_eq_true_eq.mp hp) (decide_eq_true_eq.mp hn)

/-- Equivalence between six-valued structures `QStruct L` and triple structures
`QTripleStruct L`. -/
@[expose] noncomputable def qStructEquivTripleStruct (L : Language.{u, v}) :
    QStruct.{u, v, w} L ≃ QTripleStruct.{u, v, w} L where
  toFun S :=
    { Domain := S.Domain
      nonempty := S.nonempty
      interpConst := S.interpConst
      posExt := fun P ↦ S.posExt P
      negExt := fun P ↦ S.negExt P
      conExt := fun P ↦ S.conExt P
      con_iff := fun _ _ h ↦ S.mem_posExt_iff_notMem_negExt_of_mem_conExt h }
  invFun T :=
    { Domain := T.Domain
      nonempty := T.nonempty
      interpConst := T.interpConst
      interpRel := fun {_} P xs ↦ by
        classical
        exact TwistVal.mk (decide (xs ∈ T.posExt P)) (decide (xs ∈ T.negExt P))
          (decide (xs ∈ T.conExt P)) (isSnapshot_decide (T.con_iff P xs)) }
  left_inv S := by
    classical
    cases S with
    | mk D ic ir =>
      dsimp only
      congr 1
      funext n P xs
      apply TwistVal.ext
      · simp only [TwistVal.pos_mk]
        by_cases h : xs ∈ QStruct.posExt ⟨D, ic, ir⟩ P
        · exact (decide_eq_true h).trans h.symm
        · exact (decide_eq_false h).trans (Bool.eq_false_iff.mpr h).symm
      · simp only [TwistVal.neg_mk]
        by_cases h : xs ∈ QStruct.negExt ⟨D, ic, ir⟩ P
        · exact (decide_eq_true h).trans h.symm
        · exact (decide_eq_false h).trans (Bool.eq_false_iff.mpr h).symm
      · simp only [TwistVal.rel_mk]
        by_cases h : xs ∈ QStruct.conExt ⟨D, ic, ir⟩ P
        · exact (decide_eq_true h).trans h.symm
        · exact (decide_eq_false h).trans (Bool.eq_false_iff.mpr h).symm
  right_inv T := by
    classical
    cases T with
    | mk D ic pe ne ce hc =>
      dsimp only
      congr 1 <;> funext n P <;> ext xs <;> simp

@[simp] theorem qStructEquivTripleStruct_domain {L : Language.{u, v}} (S : QStruct.{u, v, w} L) :
    (qStructEquivTripleStruct L S).Domain = S.Domain := rfl

@[simp] theorem qStructEquivTripleStruct_symm_domain {L : Language.{u, v}}
    (T : QTripleStruct.{u, v, w} L) :
    ((qStructEquivTripleStruct L).symm T).Domain = T.Domain := rfl

/-! ### 2. Diagram Expansions, Constant Overrides, and Language Reducts -/

namespace QStruct
section Ops
variable {L : Language.{u, v}}

/-- Diagram-language expansion $\widehat{\mathfrak{A}}$ over $\mathcal{L}_{\mathfrak{A}} =
L[[S.\mathrm{Domain}]]$, interpreting each fresh constant `L.con a` as `a`. -/
@[expose] def expandDiagram (S : QStruct.{u, v, w} L) :
    QStruct.{max u w, v, w} (L[[S.Domain]]) where
  Domain := S.Domain
  nonempty := S.nonempty
  interpConst c := match c with
    | .inl c₀ => S.interpConst c₀
    | .inr a => a
  interpRel {_} P xs := match P with
    | .inl P₀ => S.interpRel P₀ xs
    | .inr e => Empty.elim e

@[simp] theorem expandDiagram_domain (S : QStruct.{u, v, w} L) :
    S.expandDiagram.Domain = S.Domain := rfl

@[simp] theorem expandDiagram_interpConst_inl (S : QStruct.{u, v, w} L) (c : L.Constants) :
    S.expandDiagram.interpConst ((L.lhomWithConstants S.Domain).onFunction c) =
      S.interpConst c := rfl

@[simp] theorem expandDiagram_interpConst_con (S : QStruct.{u, v, w} L) (a : S.Domain) :
    S.expandDiagram.interpConst (L.con a) = a := rfl

@[simp] theorem expandDiagram_interpRel_inl (S : QStruct.{u, v, w} L) {n : ℕ}
    (P : L.Relations n) (xs : Fin n → S.Domain) :
    S.expandDiagram.interpRel ((L.lhomWithConstants S.Domain).onRelation P) xs =
      S.interpRel P xs := rfl

/-- Constant modification `S.withConst c a` differing from `S` only by assigning `a` to `c`. -/
@[expose] noncomputable def withConst (S : QStruct.{u, v, w} L) (c : L.Constants) (a : S.Domain) :
    QStruct.{u, v, w} L where
  Domain := S.Domain
  nonempty := S.nonempty
  interpConst d := by classical exact if d = c then a else S.interpConst d
  interpRel P xs := S.interpRel P xs

@[simp] theorem withConst_domain (S : QStruct.{u, v, w} L) (c : L.Constants) (a : S.Domain) :
    (S.withConst c a).Domain = S.Domain := rfl

@[simp] theorem withConst_interpConst_self (S : QStruct.{u, v, w} L) (c : L.Constants)
    (a : S.Domain) : (S.withConst c a).interpConst c = a := by
  classical
  change (if c = c then a else S.interpConst c) = a
  exact ite_eq_left rfl

@[simp] theorem withConst_interpConst_of_ne (S : QStruct.{u, v, w} L) {c d : L.Constants}
    (hne : d ≠ c) (a : S.Domain) : (S.withConst c a).interpConst d = S.interpConst d := by
  classical
  change (if d = c then a else S.interpConst d) = S.interpConst d
  exact ite_eq_right hne

@[simp] theorem withConst_interpRel (S : QStruct.{u, v, w} L) (c : L.Constants) (a : S.Domain)
    {n : ℕ} (P : L.Relations n) (xs : Fin n → S.Domain) :
    (S.withConst c a).interpRel P xs = S.interpRel P xs := rfl

/-- Reduct structure of `S : QStruct L'` along a language homomorphism `ϕ : L →ᴸ L'`. -/
@[expose] def reduct {L' : Language.{u', v'}} (ϕ : L →ᴸ L') (S : QStruct.{u', v', w} L') :
    QStruct.{u, v, w} L where
  Domain := S.Domain
  nonempty := S.nonempty
  interpConst c := S.interpConst (ϕ.onFunction c)
  interpRel P xs := S.interpRel (ϕ.onRelation P) xs

@[simp] theorem reduct_domain {L' : Language.{u', v'}} (ϕ : L →ᴸ L')
    (S : QStruct.{u', v', w} L') : (S.reduct ϕ).Domain = S.Domain := rfl

@[simp] theorem reduct_interpConst {L' : Language.{u', v'}} (ϕ : L →ᴸ L')
    (S : QStruct.{u', v', w} L') (c : L.Constants) :
    (S.reduct ϕ).interpConst c = S.interpConst (ϕ.onFunction c) := rfl

@[simp] theorem reduct_interpRel {L' : Language.{u', v'}} (ϕ : L →ᴸ L')
    (S : QStruct.{u', v', w} L') {n : ℕ} (P : L.Relations n) (xs : Fin n → S.Domain) :
    (S.reduct ϕ).interpRel P xs = S.interpRel (ϕ.onRelation P) xs := rfl

/-- Image of `S` under a complete twist-algebra endomorphism `e : TwistEndo`, keeping the domain
and constant interpretations unchanged and post-composing predicate interpretations with `e`. -/
@[expose] def mapTwistEndo (e : TwistEndo) (S : QStruct.{u, v, w} L) :
    QStruct.{u, v, w} L where
  Domain := S.Domain
  nonempty := S.nonempty
  interpConst := S.interpConst
  interpRel P xs := e (S.interpRel P xs)

@[simp] theorem mapTwistEndo_domain (e : TwistEndo) (S : QStruct.{u, v, w} L) :
    (S.mapTwistEndo e).Domain = S.Domain := rfl

@[simp] theorem mapTwistEndo_interpConst (e : TwistEndo) (S : QStruct.{u, v, w} L)
    (c : L.Constants) : (S.mapTwistEndo e).interpConst c = S.interpConst c := rfl

@[simp] theorem mapTwistEndo_interpRel (e : TwistEndo) (S : QStruct.{u, v, w} L) {n : ℕ}
    (P : L.Relations n) (xs : Fin n → S.Domain) :
    (S.mapTwistEndo e).interpRel P xs = e (S.interpRel P xs) := rfl

end Ops
end QStruct

/-! ### 3. Substitutional Six-Valued Valuation and Semantic Consequence ($\models_{QF}^6$) -/

section SixValSemantics
variable {L : Language.{u, v}}

/-- Closed-term evaluation in `S`, mapping constants `c` to `S.interpConst c`. -/
@[expose] noncomputable def evalTermClosed (S : QStruct.{u, v, w} L) : QTerm L → S.Domain
  | .var _ => Classical.arbitrary S.Domain
  | .const c => S.interpConst c

@[simp] theorem evalTermClosed_const (S : QStruct.{u, v, w} L) (c : L.Constants) :
    evalTermClosed S (.const c) = S.interpConst c := rfl

/-- Six-valued valuation $v^{\mathfrak{A}} : \mathrm{Form}(\mathcal{L}_{\mathfrak{A}}) \to
\mathsf{B}$ induced by `S`, interpreting quantifiers substitutionally over constants `L.con a`
(`a : S.Domain`). -/
@[expose] noncomputable def diagramVal (S : QStruct.{u, v, w} L)
    (A : QFormula (L[[S.Domain]])) : TwistVal :=
  match A with
  | .pred P ts => S.expandDiagram.interpRel P fun i ↦ evalTermClosed S.expandDiagram (ts i)
  | .neg B => (diagramVal S B).negOp
  | .and B C => (diagramVal S B).and (diagramVal S C)
  | .or B C => (diagramVal S B).or (diagramVal S C)
  | .con B => (diagramVal S B).conOp
  | .all x B => TwistVal.forallOp fun a : S.Domain ↦ diagramVal S (B.substConst x (L.con a))
  | .ex x B => TwistVal.existsOp fun a : S.Domain ↦ diagramVal S (B.substConst x (L.con a))
termination_by A.complexity
decreasing_by all_goals (simp only [QFormula.complexity_neg, QFormula.complexity_and,
  QFormula.complexity_or, QFormula.complexity_con, QFormula.complexity_all,
  QFormula.complexity_ex, QFormula.complexity_substConst]; omega)

@[simp] theorem diagramVal_pred (S : QStruct.{u, v, w} L) {n : ℕ}
    (P : (L[[S.Domain]]).Relations n) (ts : Fin n → QTerm (L[[S.Domain]])) :
    diagramVal S (.pred P ts) =
      S.expandDiagram.interpRel P fun i ↦ evalTermClosed S.expandDiagram (ts i) := by
  rw [diagramVal.eq_def S]

@[simp] theorem diagramVal_neg (S : QStruct.{u, v, w} L) (A : QFormula (L[[S.Domain]])) :
    diagramVal S A.neg = (diagramVal S A).negOp := by rw [diagramVal.eq_def S]

@[simp] theorem diagramVal_and (S : QStruct.{u, v, w} L) (A B : QFormula (L[[S.Domain]])) :
    diagramVal S (A.and B) = (diagramVal S A).and (diagramVal S B) := by rw [diagramVal.eq_def S]

@[simp] theorem diagramVal_or (S : QStruct.{u, v, w} L) (A B : QFormula (L[[S.Domain]])) :
    diagramVal S (A.or B) = (diagramVal S A).or (diagramVal S B) := by rw [diagramVal.eq_def S]

@[simp] theorem diagramVal_con (S : QStruct.{u, v, w} L) (A : QFormula (L[[S.Domain]])) :
    diagramVal S A.con = (diagramVal S A).conOp := by rw [diagramVal.eq_def S]

@[simp] theorem diagramVal_posRel (S : QStruct.{u, v, w} L) (A : QFormula (L[[S.Domain]])) :
    diagramVal S A.posRel = (diagramVal S A).conOp.and (diagramVal S A) := by
  rw [QFormula.posRel_def, diagramVal_and S, diagramVal_con S]

@[simp] theorem diagramVal_negRel (S : QStruct.{u, v, w} L) (A : QFormula (L[[S.Domain]])) :
    diagramVal S A.negRel = (diagramVal S A).conOp.and (diagramVal S A).negOp := by
  rw [QFormula.negRel_def, diagramVal_and S, diagramVal_con S, diagramVal_neg S]

@[simp] theorem diagramVal_all (S : QStruct.{u, v, w} L) (x : ℕ)
    (A : QFormula (L[[S.Domain]])) :
    diagramVal S (A.all x) =
      TwistVal.forallOp fun a : S.Domain ↦ diagramVal S (A.substConst x (L.con a)) := by
  rw [diagramVal.eq_def S]

@[simp] theorem diagramVal_ex (S : QStruct.{u, v, w} L) (x : ℕ)
    (A : QFormula (L[[S.Domain]])) :
    diagramVal S (A.ex x) =
      TwistVal.existsOp fun a : S.Domain ↦ diagramVal S (A.substConst x (L.con a)) := by
  rw [diagramVal.eq_def S]

/-- Reliability characterization of universally quantified formulas under `diagramVal`. -/
theorem rel_diagramVal_all_eq_true_iff (S : QStruct.{u, v, w} L) (x : ℕ)
    (A : QFormula (L[[S.Domain]])) :
    (diagramVal S (A.all x)).rel = true ↔
      (∀ a : S.Domain, (diagramVal S (A.substConst x (L.con a))).rel = true ∧
          (diagramVal S (A.substConst x (L.con a))).pos = true) ∨
        (∃ a : S.Domain, (diagramVal S (A.substConst x (L.con a))).rel = true ∧
          (diagramVal S (A.substConst x (L.con a))).neg = true) := by
  rw [diagramVal_all S, TwistVal.rel_forallOp_eq_true_iff]

/-- Reliability characterization of existentially quantified formulas under `diagramVal`. -/
theorem rel_diagramVal_ex_eq_true_iff (S : QStruct.{u, v, w} L) (x : ℕ)
    (A : QFormula (L[[S.Domain]])) :
    (diagramVal S (A.ex x)).rel = true ↔
      (∃ a : S.Domain, (diagramVal S (A.substConst x (L.con a))).rel = true ∧
          (diagramVal S (A.substConst x (L.con a))).pos = true) ∨
        (∀ a : S.Domain, (diagramVal S (A.substConst x (L.con a))).rel = true ∧
          (diagramVal S (A.substConst x (L.con a))).neg = true) := by
  rw [diagramVal_ex S, TwistVal.rel_existsOp_eq_true_iff]

/-- Satisfaction `S.Models A` ($\mathfrak{A} \models A$) of an `L`-formula `A` in `S`, defined by
`(diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).IsDesignated`. -/
@[expose] def QStruct.Models (S : QStruct.{u, v, w} L) (A : QFormula L) : Prop :=
  (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).IsDesignated

theorem QStruct.models_def (S : QStruct.{u, v, w} L) (A : QFormula L) :
    S.Models A = (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).IsDesignated := rfl

@[simp] theorem QStruct.models_iff (S : QStruct.{u, v, w} L) (A : QFormula L) :
    S.Models A ↔ (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).pos = true := by rfl

/-- Six-valued semantic consequence $\Gamma \models_{QF}^6 A$ over structures with domain in
`Type w`. -/
@[expose] def SixValEntailsOn (Γ : Set (QFormula L)) (A : QFormula L) : Prop :=
  ∀ S : QStruct.{u, v, w} L, (∀ B ∈ Γ, S.Models B) → S.Models A

theorem sixValEntailsOn_def (Γ : Set (QFormula L)) (A : QFormula L) :
    SixValEntailsOn.{u, v, w} Γ A =
      ∀ S : QStruct.{u, v, w} L, (∀ B ∈ Γ, S.Models B) → S.Models A := rfl

/-- Canonical six-valued semantic consequence $\Gamma \models_{QF}^6 A$ at universe level
`max u v` matching `QFormula L`. -/
abbrev SixValEntails (Γ : Set (QFormula L)) (A : QFormula L) : Prop :=
  SixValEntailsOn.{u, v, max u v} Γ A

private lemma forallOp_comp_equiv {D₁ : Type w} {D₂ : Type w'} (e : D₁ ≃ D₂)
    (f : D₂ → TwistVal) : TwistVal.forallOp f = TwistVal.forallOp (fun a ↦ f (e a)) := by
  apply TwistVal.ext
  · rw [Bool.eq_iff_iff, TwistVal.pos_forallOp_eq_true_iff, TwistVal.pos_forallOp_eq_true_iff]
    exact ⟨fun h a ↦ h (e a), fun h b ↦ by simpa using h (e.symm b)⟩
  · rw [Bool.eq_iff_iff, TwistVal.neg_forallOp_eq_true_iff, TwistVal.neg_forallOp_eq_true_iff]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩, fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩⟩
  · rw [Bool.eq_iff_iff, TwistVal.rel_forallOp_eq_true_iff, TwistVal.rel_forallOp_eq_true_iff]
    exact or_congr ⟨fun h a ↦ h (e a), fun h b ↦ by simpa using h (e.symm b)⟩
      ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩, fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩⟩

private lemma existsOp_comp_equiv {D₁ : Type w} {D₂ : Type w'} (e : D₁ ≃ D₂)
    (f : D₂ → TwistVal) : TwistVal.existsOp f = TwistVal.existsOp (fun a ↦ f (e a)) := by
  apply TwistVal.ext
  · rw [Bool.eq_iff_iff, TwistVal.pos_existsOp_eq_true_iff, TwistVal.pos_existsOp_eq_true_iff]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩, fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩⟩
  · rw [Bool.eq_iff_iff, TwistVal.neg_existsOp_eq_true_iff, TwistVal.neg_existsOp_eq_true_iff]
    exact ⟨fun h a ↦ h (e a), fun h b ↦ by simpa using h (e.symm b)⟩
  · rw [Bool.eq_iff_iff, TwistVal.rel_existsOp_eq_true_iff, TwistVal.rel_existsOp_eq_true_iff]
    exact or_congr ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩, fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩⟩
      ⟨fun h a ↦ h (e a), fun h b ↦ by simpa using h (e.symm b)⟩

private lemma diagramVal_mapLang_of_equiv_aux {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    {S₁ : QStruct.{u, v, w} L₁} {S₂ : QStruct.{u', v', w'} L₂} (e : S₁.Domain ≃ S₂.Domain)
    (ψ : L₁[[S₁.Domain]] →ᴸ L₂[[S₂.Domain]])
    (hcon : ∀ a : S₁.Domain, ψ.onFunction (L₁.con a) = L₂.con (e a))
    (hrel : ∀ {m : ℕ} (P : (L₁[[S₁.Domain]]).Relations m) (xs : Fin m → S₁.Domain),
      S₂.expandDiagram.interpRel (ψ.onRelation P) (fun i ↦ e (xs i)) =
        S₁.expandDiagram.interpRel P xs) :
    ∀ (n : ℕ) (A : QFormula (L₁[[S₁.Domain]])), A.complexity ≤ n →
      (A.freeVars = ∅ ∨ e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain) →
      (∀ c ∈ A.consts,
        S₂.expandDiagram.interpConst (ψ.onFunction c) = e (S₁.expandDiagram.interpConst c)) →
      diagramVal S₂ (A.mapLang ψ) = diagramVal S₁ A
  | 0, A, hA, _, _ => absurd A.complexity_pos (by omega)
  | _ + 1, .pred P ts, _, hvar, hc => by
    simp only [QFormula.mapLang_pred, diagramVal_pred]
    have hts : (fun i ↦ evalTermClosed S₂.expandDiagram ((ts i).mapConst (@ψ.onFunction 0))) =
        (fun i ↦ e (evalTermClosed S₁.expandDiagram (ts i))) := by
      funext i
      cases hti : ts i with
      | var y =>
        rcases hvar with hfree | harb
        · exfalso
          have hm : y ∈ (QFormula.pred P ts).freeVars := by
            simp only [QFormula.freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, by simp [hti]⟩
          simp [hfree] at hm
        · exact harb.symm
      | const c =>
        exact hc c (Set.mem_iUnion.mpr ⟨i, hti ▸ Set.mem_singleton c⟩)
    rw [hts]; exact hrel P _
  | n + 1, .neg B, hA, hvar, hc => by
    simp only [QFormula.complexity_neg] at hA
    simp only [QFormula.mapLang_neg, diagramVal_neg]
    exact congrArg TwistVal.negOp (diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n B (by omega)
      hvar hc)
  | n + 1, .con B, hA, hvar, hc => by
    simp only [QFormula.complexity_con] at hA
    simp only [QFormula.mapLang_con, diagramVal_con]
    exact congrArg TwistVal.conOp (diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n B (by omega)
      hvar hc)
  | n + 1, .and B C, hA, hvar, hc => by
    simp only [QFormula.complexity_and] at hA
    have hvarB : B.freeVars = ∅ ∨
        e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain :=
      hvar.imp (fun hf ↦ by
        simp only [QFormula.freeVars_and, Finset.union_eq_empty] at hf; exact hf.1) id
    have hvarC : C.freeVars = ∅ ∨
        e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain :=
      hvar.imp (fun hf ↦ by
        simp only [QFormula.freeVars_and, Finset.union_eq_empty] at hf; exact hf.2) id
    simp only [QFormula.mapLang_and, diagramVal_and]
    rw [diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n B (by omega) hvarB
        (fun c hm ↦ hc c (.inl hm)),
      diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n C (by omega) hvarC
        (fun c hm ↦ hc c (.inr hm))]
  | n + 1, .or B C, hA, hvar, hc => by
    simp only [QFormula.complexity_or] at hA
    have hvarB : B.freeVars = ∅ ∨
        e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain :=
      hvar.imp (fun hf ↦ by
        simp only [QFormula.freeVars_or, Finset.union_eq_empty] at hf; exact hf.1) id
    have hvarC : C.freeVars = ∅ ∨
        e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain :=
      hvar.imp (fun hf ↦ by
        simp only [QFormula.freeVars_or, Finset.union_eq_empty] at hf; exact hf.2) id
    simp only [QFormula.mapLang_or, diagramVal_or]
    rw [diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n B (by omega) hvarB
        (fun c hm ↦ hc c (.inl hm)),
      diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n C (by omega) hvarC
        (fun c hm ↦ hc c (.inr hm))]
  | n + 1, .all x B, hA, hvar, hc => by
    simp only [QFormula.complexity_all] at hA
    simp only [QFormula.mapLang_all, diagramVal_all]
    rw [forallOp_comp_equiv e]; congr 1; funext a
    rw [← hcon a, ← QFormula.substConst_mapLang]
    have hvar' : (B.substConst x (L₁.con a)).freeVars = ∅ ∨
        e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain :=
      hvar.imp (fun hf ↦ by simp only [QFormula.freeVars_substConst]; exact hf) id
    refine diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n _ (by simp; omega) hvar' fun c hm ↦ ?_
    rcases QFormula.consts_substConst_subset B x (L₁.con a) hm with rfl | hmB
    · simp [hcon a]
    · exact hc c hmB
  | n + 1, .ex x B, hA, hvar, hc => by
    simp only [QFormula.complexity_ex] at hA
    simp only [QFormula.mapLang_ex, diagramVal_ex]
    rw [existsOp_comp_equiv e]; congr 1; funext a
    rw [← hcon a, ← QFormula.substConst_mapLang]
    have hvar' : (B.substConst x (L₁.con a)).freeVars = ∅ ∨
        e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain :=
      hvar.imp (fun hf ↦ by simp only [QFormula.freeVars_substConst]; exact hf) id
    refine diagramVal_mapLang_of_equiv_aux e ψ hcon hrel n _ (by simp; omega) hvar' fun c hm ↦ ?_
    rcases QFormula.consts_substConst_subset B x (L₁.con a) hm with rfl | hmB
    · simp [hcon a]
    · exact hc c hmB

/-- Diagram-valuation invariance along an equivalence of domains `e : S₁.Domain ≃ S₂.Domain` and
a language homomorphism `ψ : L₁[[S₁.Domain]] →ᴸ L₂[[S₂.Domain]]` preserving diagram constants and
predicates. -/
theorem diagramVal_mapLang_of_equiv {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    {S₁ : QStruct.{u, v, w} L₁} {S₂ : QStruct.{u', v', w'} L₂} (e : S₁.Domain ≃ S₂.Domain)
    (ψ : L₁[[S₁.Domain]] →ᴸ L₂[[S₂.Domain]])
    (hcon : ∀ a : S₁.Domain, ψ.onFunction (L₁.con a) = L₂.con (e a))
    (hrel : ∀ {m : ℕ} (P : (L₁[[S₁.Domain]]).Relations m) (xs : Fin m → S₁.Domain),
      S₂.expandDiagram.interpRel (ψ.onRelation P) (fun i ↦ e (xs i)) =
        S₁.expandDiagram.interpRel P xs)
    {A : QFormula (L₁[[S₁.Domain]])}
    (hvar : A.freeVars = ∅ ∨ e (Classical.arbitrary S₁.Domain) = Classical.arbitrary S₂.Domain)
    (hc : ∀ c ∈ A.consts,
      S₂.expandDiagram.interpConst (ψ.onFunction c) = e (S₁.expandDiagram.interpConst c)) :
    diagramVal S₂ (A.mapLang ψ) = diagramVal S₁ A :=
  diagramVal_mapLang_of_equiv_aux e ψ hcon hrel A.complexity A le_rfl hvar hc

/-- Invariance of `diagramVal` under overriding a constant `c` not occurring in `A`. -/
theorem diagramVal_withConst_eq_of_notMem (S : QStruct.{u, v, w} L) {c : L.Constants}
    (a : S.Domain) {A : QFormula (L[[S.Domain]])}
    (hc : (L.lhomWithConstants S.Domain).onFunction c ∉ A.consts) :
    diagramVal (S.withConst c a) A = diagramVal S A := by
  have h := @diagramVal_mapLang_of_equiv L L S (S.withConst c a) (Equiv.refl S.Domain)
    (Language.LHom.id (L[[S.Domain]])) (fun _ ↦ rfl)
    (fun {m} P xs ↦ by rcases P with P₀ | e <;> [rfl; exact Empty.elim e])
    A (.inr rfl) fun d hd ↦ by
      rcases d with d₀ | b
      · have hne : d₀ ≠ c := fun h ↦ hc (h ▸ hd)
        change (S.withConst c a).interpConst d₀ = S.interpConst d₀
        exact QStruct.withConst_interpConst_of_ne S hne a
      · rfl
  exact (congrArg (fun X : QFormula (L[[S.Domain]]) ↦ diagramVal (S.withConst c a) X)
    (QFormula.mapLang_id A)).symm.trans h

/-- Invariance of `QStruct.Models` under overriding a constant `c` not occurring in `A`. -/
theorem QStruct.models_withConst_iff_of_notMem (S : QStruct.{u, v, w} L) {c : L.Constants}
    (a : S.Domain) {A : QFormula L} (hc : c ∉ A.consts) :
    (S.withConst c a).Models A ↔ S.Models A := by
  have hc' : (L.lhomWithConstants S.Domain).onFunction c ∉
      (A.mapLang (L.lhomWithConstants S.Domain)).consts := by
    rw [QFormula.consts_mapLang]
    rintro ⟨d, hd, hdc⟩
    exact hc ((Language.lhomWithConstants_injective L S.Domain).onFunction hdc ▸ hd)
  simp only [QStruct.models_iff, QStruct.withConst_domain]
  rw [diagramVal_withConst_eq_of_notMem S a hc']

/-- Semantic substitution identity: evaluating `A(c/x)` in `S.withConst c a` equals evaluating
`A(L.con a/x)` in `S` whenever `c` does not occur in `A`. -/
theorem diagramVal_withConst_substConst (S : QStruct.{u, v, w} L) {c : L.Constants}
    (a : S.Domain) (x : ℕ) {A : QFormula (L[[S.Domain]])}
    (hc : (L.lhomWithConstants S.Domain).onFunction c ∉ A.consts) :
    diagramVal (S.withConst c a)
        (A.substConst x ((L.lhomWithConstants S.Domain).onFunction c)) =
      diagramVal S (A.substConst x (L.con a)) := by
  classical
  let ic : (L[[S.Domain]]).Constants := (L.lhomWithConstants S.Domain).onFunction c
  let f : (L[[S.Domain]]).Constants → (L[[S.Domain]]).Constants :=
    fun d ↦ if d = ic then L.con a else d
  have hcon_eq : ∀ b : S.Domain, f (L.con b) = L.con b := fun b ↦ by
    dsimp only [f]
    split_ifs with he
    · dsimp only [ic, Language.con, Language.lhomWithConstants] at he
      cases he
    · rfl
  have hmap : (A.substConst x ic).mapLang (QFormula.ofConstMap f) =
      A.substConst x (L.con a) := by
    rw [QFormula.mapLang_ofConstMap, QFormula.substConst_mapConst]
    have hfA : A.mapConst f = A := by
      have hid : A.mapConst id = A := QFormula.mapConst_id A
      conv_rhs => rw [← hid]
      refine QFormula.mapConst_eq_of_eqOn fun d hd ↦ ?_
      change f d = d
      dsimp only [f]; rw [ite_eq_right_iff]; intro he; subst he; exact absurd hd hc
    have hfc : f ic = L.con a := by dsimp only [f]; simp
    rw [hfA, hfc]
  have h := @diagramVal_mapLang_of_equiv L L (S.withConst c a) S (Equiv.refl S.Domain)
    (QFormula.ofConstMap f) (fun b ↦ hcon_eq b)
    (fun {m} P xs ↦ by rcases P with P₀ | e <;> [rfl; exact Empty.elim e])
    (A.substConst x ic) (.inr rfl) fun d _ ↦ by
      rcases d with d₀ | b
      · change S.expandDiagram.interpConst (f ((L.lhomWithConstants S.Domain).onFunction d₀)) =
          (S.withConst c a).interpConst d₀
        dsimp only [f]; split_ifs with he
        · have hdc : d₀ = c := (Language.lhomWithConstants_injective L S.Domain).onFunction he
          subst hdc
          change a = (S.withConst d₀ a).interpConst d₀
          exact (QStruct.withConst_interpConst_self S d₀ a).symm
        · have hdc : d₀ ≠ c := fun e ↦
            he (congrArg (@Language.LHom.onFunction _ _ (L.lhomWithConstants S.Domain) 0) e)
          change S.interpConst d₀ = (S.withConst c a).interpConst d₀
          exact (QStruct.withConst_interpConst_of_ne S hdc a).symm
      · change S.expandDiagram.interpConst (f (L.con b)) = b
        rw [hcon_eq b]; rfl
  exact h.symm.trans (congrArg (fun X : QFormula (L[[S.Domain]]) ↦ diagramVal S X) hmap)

/-- Congruence of constant substitution under `diagramVal`: whenever two constants evaluate to
the same domain element in `S.expandDiagram`, substituting either gives the same value. -/
private lemma diagramVal_substConst_congr_aux (S : QStruct.{u, v, w} L) :
    ∀ (n : ℕ) (B : QFormula (L[[S.Domain]])), B.complexity ≤ n →
      ∀ (x : ℕ) {c₁ c₂ : (L[[S.Domain]]).Constants},
        S.expandDiagram.interpConst c₁ = S.expandDiagram.interpConst c₂ →
        diagramVal S (B.substConst x c₁) = diagramVal S (B.substConst x c₂)
  | 0, B, hB, _, _, _, _ => absurd B.complexity_pos (by omega)
  | _ + 1, .pred P ts, _, x, c₁, c₂, hce => by
    simp only [QFormula.substConst_pred, diagramVal_pred]
    congr 1; funext i
    cases ts i with
    | var y =>
      by_cases hy : y = x
      · subst hy
        simp only [QTerm.substConst_var_self, evalTermClosed_const]
        exact hce
      · simp only [QTerm.substConst_var_of_ne _ hy]
    | const d => rfl
  | n + 1, .neg B, hB, x, c₁, c₂, hce => by
    simp only [QFormula.complexity_neg] at hB
    simp only [QFormula.substConst_neg, diagramVal_neg]
    exact congrArg TwistVal.negOp
      (diagramVal_substConst_congr_aux S n B (by omega) x hce)
  | n + 1, .con B, hB, x, c₁, c₂, hce => by
    simp only [QFormula.complexity_con] at hB
    simp only [QFormula.substConst_con, diagramVal_con]
    exact congrArg TwistVal.conOp
      (diagramVal_substConst_congr_aux S n B (by omega) x hce)
  | n + 1, .and B C, hB, x, c₁, c₂, hce => by
    simp only [QFormula.complexity_and] at hB
    simp only [QFormula.substConst_and, diagramVal_and]
    rw [diagramVal_substConst_congr_aux S n B (by omega) x hce,
      diagramVal_substConst_congr_aux S n C (by omega) x hce]
  | n + 1, .or B C, hB, x, c₁, c₂, hce => by
    simp only [QFormula.complexity_or] at hB
    simp only [QFormula.substConst_or, diagramVal_or]
    rw [diagramVal_substConst_congr_aux S n B (by omega) x hce,
      diagramVal_substConst_congr_aux S n C (by omega) x hce]
  | n + 1, .all y B, hB, x, c₁, c₂, hce => by
    simp only [QFormula.complexity_all] at hB
    by_cases hy : y = x
    · subst hy; simp
    · simp only [QFormula.substConst_all_of_ne hy, diagramVal_all]
      congr 1; funext a
      rw [QFormula.substConst_comm (Ne.symm hy), QFormula.substConst_comm (Ne.symm hy)]
      exact diagramVal_substConst_congr_aux S n _ (by simp; omega) x hce
  | n + 1, .ex y B, hB, x, c₁, c₂, hce => by
    simp only [QFormula.complexity_ex] at hB
    by_cases hy : y = x
    · subst hy; simp
    · simp only [QFormula.substConst_ex_of_ne hy, diagramVal_ex]
      congr 1; funext a
      rw [QFormula.substConst_comm (Ne.symm hy), QFormula.substConst_comm (Ne.symm hy)]
      exact diagramVal_substConst_congr_aux S n _ (by simp; omega) x hce

/-- Evaluating `B(c/x)` in `S` equals evaluating `B(L.con (S.interpConst c)/x)` in `S`. -/
theorem diagramVal_substConst_inl (S : QStruct.{u, v, w} L) (B : QFormula (L[[S.Domain]]))
    (x : ℕ) (c : L.Constants) :
    diagramVal S (B.substConst x ((L.lhomWithConstants S.Domain).onFunction c)) =
      diagramVal S (B.substConst x (L.con (S.interpConst c))) :=
  diagramVal_substConst_congr_aux S B.complexity B le_rfl x rfl

/-- Diagram-valuation invariance under taking the `ϕ`-reduct along `ϕ : L →ᴸ L'`. -/
theorem diagramVal_reduct {L' : Language.{u', v'}} (ϕ : L →ᴸ L') (S : QStruct.{u', v', w} L')
    (A : QFormula (L[[S.Domain]])) :
    diagramVal (S.reduct ϕ) A = diagramVal S (A.mapLang (ϕ.addConstants S.Domain)) := by
  have h := @diagramVal_mapLang_of_equiv L L' (S.reduct ϕ) S (Equiv.refl S.Domain)
    (ϕ.addConstants S.Domain) (fun _ ↦ rfl)
    (fun {m} P xs ↦ by rcases P with P₀ | e <;> [rfl; exact Empty.elim e])
    A (.inr rfl) fun d _ ↦ by rcases d with d₀ | b <;> rfl
  exact h.symm

private lemma mapLang_lhomWithConstants_addConstants {L' : Language.{u', v'}} (ϕ : L →ᴸ L')
    (α : Type w) (A : QFormula L) :
    (A.mapLang (L.lhomWithConstants α)).mapLang (ϕ.addConstants α) =
      (A.mapLang ϕ).mapLang (L'.lhomWithConstants α) := by
  rw [QFormula.mapLang_comp, QFormula.mapLang_comp]
  have heq : (ϕ.addConstants α).comp (L.lhomWithConstants α) =
      (L'.lhomWithConstants α).comp ϕ := by ext <;> rfl
  rw [heq]

/-- Satisfaction invariance under taking the `ϕ`-reduct along `ϕ : L →ᴸ L'`:
`(S.reduct ϕ).Models A ↔ S.Models (A.mapLang ϕ)`. -/
theorem QStruct.models_reduct_iff {L' : Language.{u', v'}} (ϕ : L →ᴸ L')
    (S : QStruct.{u', v', w} L') (A : QFormula L) :
    (S.reduct ϕ).Models A ↔ S.Models (A.mapLang ϕ) := by
  simp only [QStruct.models_def, QStruct.reduct_domain]
  rw [diagramVal_reduct ϕ S, mapLang_lhomWithConstants_addConstants]

private lemma diagramVal_mapTwistEndo_aux (e : TwistEndo) (S : QStruct.{u, v, w} L) :
    ∀ (n : ℕ) (A : QFormula (L[[S.Domain]])), A.complexity ≤ n →
      diagramVal (S.mapTwistEndo e) A = e (diagramVal S A)
  | 0, A, hA => absurd A.complexity_pos (by omega)
  | n + 1, .pred P ts, _ => by
    rcases P with P₀ | e₀
    · have hts : (fun i ↦ evalTermClosed (S.mapTwistEndo e).expandDiagram (ts i)) =
          (fun i ↦ evalTermClosed S.expandDiagram (ts i)) := by
        funext i
        cases ts i with
        | var _ => rfl
        | const c => rcases c with c₀ | a <;> rfl
      refine (diagramVal_pred (S.mapTwistEndo e) (Sum.inl P₀) ts).trans ?_
      refine Eq.trans ?_ (congrArg e (diagramVal_pred S (Sum.inl P₀) ts).symm)
      rw [hts]; rfl
    · exact Empty.elim e₀
  | n + 1, .neg B, hA => by
    simp only [QFormula.complexity_neg] at hA
    exact (diagramVal_neg (S.mapTwistEndo e) B).trans
      ((congrArg TwistVal.negOp (diagramVal_mapTwistEndo_aux e S n B (by omega))).trans
        ((e.map_negOp (diagramVal S B)).symm.trans (congrArg e (diagramVal_neg S B).symm)))
  | n + 1, .con B, hA => by
    simp only [QFormula.complexity_con] at hA
    exact (diagramVal_con (S.mapTwistEndo e) B).trans
      ((congrArg TwistVal.conOp (diagramVal_mapTwistEndo_aux e S n B (by omega))).trans
        ((e.map_conOp (diagramVal S B)).symm.trans (congrArg e (diagramVal_con S B).symm)))
  | n + 1, .and B C, hA => by
    simp only [QFormula.complexity_and] at hA
    exact (diagramVal_and (S.mapTwistEndo e) B C).trans
      ((congrArg₂ TwistVal.and (diagramVal_mapTwistEndo_aux e S n B (by omega))
        (diagramVal_mapTwistEndo_aux e S n C (by omega))).trans
        ((e.map_and (diagramVal S B) (diagramVal S C)).symm.trans
          (congrArg e (diagramVal_and S B C).symm)))
  | n + 1, .or B C, hA => by
    simp only [QFormula.complexity_or] at hA
    exact (diagramVal_or (S.mapTwistEndo e) B C).trans
      ((congrArg₂ TwistVal.or (diagramVal_mapTwistEndo_aux e S n B (by omega))
        (diagramVal_mapTwistEndo_aux e S n C (by omega))).trans
        ((e.map_or (diagramVal S B) (diagramVal S C)).symm.trans
          (congrArg e (diagramVal_or S B C).symm)))
  | n + 1, .all x B, hA => by
    simp only [QFormula.complexity_all] at hA
    exact (diagramVal_all (S.mapTwistEndo e) x B).trans
      ((congrArg TwistVal.forallOp
        (funext fun a ↦ diagramVal_mapTwistEndo_aux e S n _ (by simp; omega))).trans
        ((e.map_forallOp fun a ↦ diagramVal S (B.substConst x (L.con a))).symm.trans
          (congrArg e (diagramVal_all S x B).symm)))
  | n + 1, .ex x B, hA => by
    simp only [QFormula.complexity_ex] at hA
    exact (diagramVal_ex (S.mapTwistEndo e) x B).trans
      ((congrArg TwistVal.existsOp
        (funext fun a ↦ diagramVal_mapTwistEndo_aux e S n _ (by simp; omega))).trans
        ((e.map_existsOp fun a ↦ diagramVal S (B.substConst x (L.con a))).symm.trans
          (congrArg e (diagramVal_ex S x B).symm)))

/-- Complete-endomorphism functoriality for `diagramVal`:
`diagramVal (S.mapTwistEndo e) A = e (diagramVal S A)`. -/
theorem diagramVal_mapTwistEndo (e : TwistEndo) (S : QStruct.{u, v, w} L)
    (A : QFormula (L[[S.Domain]])) :
    diagramVal (S.mapTwistEndo e) A = e (diagramVal S A) :=
  diagramVal_mapTwistEndo_aux e S A.complexity A le_rfl

/-- Satisfaction functoriality under `TwistEndo`: `(S.mapTwistEndo e).Models A ↔
(e (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain)))).IsDesignated`. -/
theorem QStruct.models_mapTwistEndo_iff (e : TwistEndo) (S : QStruct.{u, v, w} L) (A : QFormula L) :
    (S.mapTwistEndo e).Models A ↔
      (e (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain)))).IsDesignated := by
  simp only [QStruct.models_def, QStruct.mapTwistEndo_domain]
  rw [diagramVal_mapTwistEndo e S]

end SixValSemantics

end
end Papers.arxiv_2604_18526
