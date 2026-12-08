module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07387.ArithmeticEncoding
public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.GodelCoding
public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
public import PaperLib.ModelTheory.Arithmetic.GodelCoding
import PaperLib.ModelTheory.Arithmetic.SyntaxCoding

/-!
# Standard Translation of First-Order Arithmetic and Corollary 3

This module formalizes the standard translation $\alpha \mapsto \alpha^*$ from first-order ordered
arithmetic (`FirstOrder.Language.arithmetic`) into quantified conditional logic (`CondFormula`),
together with Corollary 3 (`\label{main-cor}`, lines 781–791), open-formula relativization and
boundary witnesses, and the primitive-recursive Gödel-code reduction $\ulcorner \alpha \urcorner
\mapsto \ulcorner \mathrm{AX} \to \alpha^* \urcorner$ of Kocurek, Walsh, and Weiss, *Stalnaker's
logical problem of conditionals is unsolvable* (`arXiv:2608.07387v1`), under standard Lean axioms:

- **Standard Translation $\alpha^*$ (lines 781–782)**: `termFreeVarBound`, `freeVarBound`,
  `termEvalForm`, `boundedFormulaTrans`, `arithFormulaTrans`, and `arithSentenceTrans`, with
  compatibility `arithFormulaTrans_relabel_empty`, sentence closedness
  `occursFree_arithSentenceTrans`, and `{F^1, A^3, M^3}`-fragment membership.
- **Corollary 3 (`\label{main-cor}`, lines 784–791)**: `realize_iff_satisfies_arithFormulaTrans`,
  together with `models_nat_iff_satisfies_arithSentenceTrans` and
  `models_nat_iff_worldSatisfies_arithSentenceTrans`.
- **Open-Formula Relativization & Boundary Witness**: `closeFreeVarsN`, `relativizeFreeVars`,
  `forall_realize_iff_worldSatisfies_relativizeFreeVars`, and `openEqSelfFormula` ($x_0 = x_0$).
- **Primitive-Recursive Code Reduction**: `arithCodeToCondCode : ℕ → ℕ`,
  `primrec_arithCodeToCondCode`, and `arithCodeToCondCode_encodeSentence`.
-/

public section

namespace Papers.arxiv_2608_07387

open ConditionalLogic FirstOrder FirstOrder.Language

universe u v

/-! ### 1. Free-Variable Bounds and the Standard Translation $\alpha^*$ -/

private def termVarBound {V : Type*} (varMap : V → ℕ) {k : ℕ} :
    Language.arithmetic.Term (V ⊕ Fin k) → ℕ
  | .var (.inl x) => varMap x + 1
  | .var (.inr _) | .func (.inl .zero) _ | .func (.inl .one) _ => 0
  | .func (.inl .add) ts | .func (.inl .mul) ts =>
      max (termVarBound varMap (ts 0)) (termVarBound varMap (ts 1))
  | .func (.inr f) _ => f.elim

private def formulaVarBound {V : Type*} (varMap : V → ℕ) :
    ∀ {k : ℕ}, Language.arithmetic.BoundedFormula V k → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => max (termVarBound varMap t₁) (termVarBound varMap t₂)
  | _, .rel (.inl r) _ => r.elim
  | _, .rel (.inr .le) ts => max (termVarBound varMap (ts 0)) (termVarBound varMap (ts 1))
  | _, .imp φ₁ φ₂ => max (formulaVarBound varMap φ₁) (formulaVarBound varMap φ₂)
  | _, .all φ => formulaVarBound varMap φ

/-- Least strict upper bound on free variables `Sum.inl x` occurring in an arithmetic term
`t : Language.arithmetic.Term (ℕ ⊕ Fin k)` (`0` when no free variable occurs). -/
def termFreeVarBound {k : ℕ} (t : Language.arithmetic.Term (ℕ ⊕ Fin k)) : ℕ := termVarBound id t

/-- Least strict upper bound on free variables `Sum.inl x` occurring in a bounded arithmetic
formula `φ : Language.arithmetic.BoundedFormula ℕ k` (`0` when no free variable occurs). -/
def freeVarBound {k : ℕ} (φ : Language.arithmetic.BoundedFormula ℕ k) : ℕ := formulaVarBound id φ

@[simp] theorem termFreeVarBound_var_inl {k : ℕ} (x : ℕ) :
    termFreeVarBound (.var (.inl x) : Language.arithmetic.Term (ℕ ⊕ Fin k)) = x + 1 := by rfl
@[simp] theorem termFreeVarBound_var_inr {k : ℕ} (i : Fin k) :
    termFreeVarBound (.var (.inr i) : Language.arithmetic.Term (ℕ ⊕ Fin k)) = 0 := by rfl
@[simp] theorem freeVarBound_falsum {k : ℕ} :
    freeVarBound (.falsum : Language.arithmetic.BoundedFormula ℕ k) = 0 := by rfl
@[simp] theorem freeVarBound_equal {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (ℕ ⊕ Fin k)) :
    freeVarBound (t₁.bdEqual t₂) = max (termFreeVarBound t₁) (termFreeVarBound t₂) := by rfl
@[simp] theorem freeVarBound_imp {k : ℕ} (φ₁ φ₂ : Language.arithmetic.BoundedFormula ℕ k) :
    freeVarBound (φ₁.imp φ₂) = max (freeVarBound φ₁) (freeVarBound φ₂) := by rfl
@[simp] theorem freeVarBound_all {k : ℕ} (φ : Language.arithmetic.BoundedFormula ℕ (k + 1)) :
    freeVarBound φ.all = freeVarBound φ := by rfl

private abbrev binEx (v₁ v₂ : ℕ) (f₀ f₁ tail : CondFormula) : CondFormula :=
  .ex v₁ ((NForm v₁).and (.ex v₂ ((NForm v₂).and (f₀.and (f₁.and tail)))))

/-- Relational flattening of an arithmetic term `t : Language.arithmetic.Term (V ⊕ Fin k)` into a
`CondFormula` asserting that `t` evaluates modulo `≡_w` to variable `outVar`, allocating bound
quantifier variables `Sum.inr i` at even offsets `B + 2 * i.val` and auxiliary flattening
variables at odd offsets `B + 2 * m + 1`. -/
def termEvalForm (B : ℕ) {V : Type*} (varMap : V → ℕ) {k : ℕ} :
    Language.arithmetic.Term (V ⊕ Fin k) → ℕ → ℕ → CondFormula
  | .var (.inl x), outVar, _ => equivForm (varMap x) outVar
  | .var (.inr i), outVar, _ => equivForm (B + 2 * i.val) outVar
  | .func (.inl .zero) _, outVar, _ => ZForm outVar
  | .func (.inl .one) _, outVar, m =>
      let z := B + 2 * m + 1
      .ex z ((NForm z).and ((ZForm z).and (SForm z outVar)))
  | .func (.inl .add) ts, outVar, m =>
      let v₁ := B + 2 * m + 1; let v₂ := B + 2 * (m + 1) + 1
      binEx v₁ v₂ (termEvalForm B varMap (ts 0) v₁ (m + 2))
        (termEvalForm B varMap (ts 1) v₂ (m + 2)) (AAtom v₁ v₂ outVar)
  | .func (.inl .mul) ts, outVar, m =>
      let v₁ := B + 2 * m + 1; let v₂ := B + 2 * (m + 1) + 1
      binEx v₁ v₂ (termEvalForm B varMap (ts 0) v₁ (m + 2))
        (termEvalForm B varMap (ts 1) v₂ (m + 2)) (MAtom v₁ v₂ outVar)
  | .func (.inr f) _, _, _ => f.elim

/-- Standard translation of a bounded arithmetic formula `Language.arithmetic.BoundedFormula V k`
into `CondFormula` with base variable offset `B` and free-variable map `varMap`, restricting
quantifiers to `NForm`. -/
def boundedFormulaTrans (B : ℕ) {V : Type*} (varMap : V → ℕ) :
    ∀ {k : ℕ}, Language.arithmetic.BoundedFormula V k → CondFormula
  | _, .falsum => .bot
  | _, .equal t₁ t₂ =>
      binEx (B + 1) (B + 3) (termEvalForm B varMap t₁ (B + 1) 2)
        (termEvalForm B varMap t₂ (B + 3) 2) (equivForm (B + 1) (B + 3))
  | _, .rel (.inl r) _ => r.elim
  | _, .rel (.inr .le) ts =>
      binEx (B + 1) (B + 3) (termEvalForm B varMap (ts 0) (B + 1) 2)
        (termEvalForm B varMap (ts 1) (B + 3) 2)
        ((ltForm (B + 1) (B + 3)).or (equivForm (B + 1) (B + 3)))
  | _, .imp φ₁ φ₂ => .imp (boundedFormulaTrans B varMap φ₁) (boundedFormulaTrans B varMap φ₂)
  | k, .all φ => .all (B + 2 * k) ((NForm (B + 2 * k)).imp (boundedFormulaTrans B varMap φ))

/-- Standard translation $\alpha^*$ of an arithmetic formula `α : Language.arithmetic.Formula ℕ`
into `CondFormula`. -/
def arithFormulaTrans (α : Language.arithmetic.Formula ℕ) : CondFormula :=
  boundedFormulaTrans (freeVarBound α) id α
/-- Definitional unfolding of `arithFormulaTrans`. -/
theorem arithFormulaTrans_def (α : Language.arithmetic.Formula ℕ) :
    arithFormulaTrans α = boundedFormulaTrans (freeVarBound α) id α := by rfl

/-- Standard translation $\alpha^*$ of a closed arithmetic sentence
`α : Language.arithmetic.Sentence` into `CondFormula`. -/
def arithSentenceTrans (α : Language.arithmetic.Sentence) : CondFormula :=
  boundedFormulaTrans 0 Empty.elim α
/-- Definitional unfolding of `arithSentenceTrans`. -/
theorem arithSentenceTrans_def (α : Language.arithmetic.Sentence) :
    arithSentenceTrans α = boundedFormulaTrans 0 Empty.elim α := by rfl

private lemma termVarBound_empty {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termVarBound Empty.elim t = 0 := by
  induction t with
  | var s => rcases s with e | _; exacts [e.elim, rfl]
  | func f _ ih => rcases f with f | f; · cases f <;> simp [termVarBound, ih]
                   · exact f.elim

private lemma formulaVarBound_empty :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k), formulaVarBound Empty.elim φ = 0
  | _, .falsum => rfl
  | _, .equal _ _ | _, .rel (.inr .le) _ => by simp [formulaVarBound, termVarBound_empty]
  | _, .rel (.inl r) _ => r.elim
  | _, .imp φ₁ φ₂ => by
      simp [formulaVarBound, formulaVarBound_empty φ₁, formulaVarBound_empty φ₂]
  | _, .all φ => formulaVarBound_empty φ

private lemma termRelabel_emptyAux {k : ℕ} (B outVar m : ℕ)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    termVarBound id
      (t.relabel (@BoundedFormula.relabelAux Empty ℕ 0 (Sum.inl ∘ Empty.elim) k)) = 0 ∧
    termEvalForm B id
      (t.relabel (@BoundedFormula.relabelAux Empty ℕ 0 (Sum.inl ∘ Empty.elim) k)) outVar m =
      termEvalForm B Empty.elim t outVar m := by
  induction t generalizing outVar m with
  | var s => rcases s with e | _; · exact e.elim
             · simp [Term.relabel, BoundedFormula.relabelAux, termVarBound, termEvalForm]
  | func f _ ih =>
    rcases f with f | f
    · cases f
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · simp [Term.relabel, termVarBound, termEvalForm, (ih 0 0 0).1, (ih 1 0 0).1,
          (ih 0 _ _).2, (ih 1 _ _).2]
      · simp [Term.relabel, termVarBound, termEvalForm, (ih 0 0 0).1, (ih 1 0 0).1,
          (ih 0 _ _).2, (ih 1 _ _).2]
    · exact f.elim

private lemma freeVarBound_and_trans_relabel_empty (B : ℕ) :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      formulaVarBound id (@BoundedFormula.relabel _ Empty ℕ 0 (Sum.inl ∘ Empty.elim) k φ) = 0 ∧
      boundedFormulaTrans B id (@BoundedFormula.relabel _ Empty ℕ 0 (Sum.inl ∘ Empty.elim) k φ) =
        boundedFormulaTrans B Empty.elim φ
  | _, .falsum => ⟨rfl, rfl⟩
  | _, .equal t₁ t₂ => by
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, formulaVarBound,
        boundedFormulaTrans]
      exact ⟨by rw [(termRelabel_emptyAux B 0 0 t₁).1, (termRelabel_emptyAux B 0 0 t₂).1,
        max_self], by rw [(termRelabel_emptyAux B (B + 1) 2 t₁).2,
        (termRelabel_emptyAux B (B + 3) 2 t₂).2]⟩
  | _, .rel (.inl r) _ => r.elim
  | _, .rel (.inr .le) ts => by
      have h0 := termRelabel_emptyAux B (B + 1) 2 (ts 0)
      have h1 := termRelabel_emptyAux B (B + 3) 2 (ts 1)
      refine ⟨?_, ?_⟩
      · change max (termVarBound id (Term.relabel _ (ts 0)))
          (termVarBound id (Term.relabel _ (ts 1))) = 0
        rw [h0.1, h1.1, max_self]
      · change binEx (B + 1) (B + 3) (termEvalForm B id (Term.relabel _ (ts 0)) (B + 1) 2)
          (termEvalForm B id (Term.relabel _ (ts 1)) (B + 3) 2) _ =
          boundedFormulaTrans B Empty.elim (BoundedFormula.rel (Sum.inr Language.orderRel.le) ts)
        rw [h0.2, h1.2]; rfl
  | _, .imp φ₁ φ₂ => by
      have h1 := freeVarBound_and_trans_relabel_empty B φ₁
      have h2 := freeVarBound_and_trans_relabel_empty B φ₂
      rw [BoundedFormula.relabel_imp, formulaVarBound, boundedFormulaTrans, boundedFormulaTrans,
        h1.1, h2.1, h1.2, h2.2, max_self]; exact ⟨rfl, rfl⟩
  | _, .all φ => by
      have h := freeVarBound_and_trans_relabel_empty B φ
      rw [BoundedFormula.relabel_all, formulaVarBound, boundedFormulaTrans, boundedFormulaTrans,
        h.1, h.2, Nat.zero_add]; exact ⟨rfl, rfl⟩

/-- Relabeling a closed arithmetic sentence into `Language.arithmetic.Formula ℕ` has
`freeVarBound = 0`. -/
@[simp] theorem freeVarBound_relabel_empty (α : Language.arithmetic.Sentence) :
    freeVarBound (α.relabel Empty.elim) = 0 :=
  (freeVarBound_and_trans_relabel_empty 0 α).1

/-- On closed sentences relabeled via `Empty.elim`, `arithFormulaTrans` coincides identically
with `arithSentenceTrans`. -/
theorem arithFormulaTrans_relabel_empty (α : Language.arithmetic.Sentence) :
    arithFormulaTrans (α.relabel Empty.elim) = arithSentenceTrans α := by
  rw [arithFormulaTrans_def, freeVarBound_relabel_empty, arithSentenceTrans_def]
  exact (freeVarBound_and_trans_relabel_empty 0 α).2

private lemma occursFree_ex_eq_true {z x : ℕ} {φ : CondFormula}
    (h : (CondFormula.ex z φ).occursFree x = true) : x ≠ z ∧ φ.occursFree x = true := by
  rw [CondFormula.occursFree_ex] at h; split_ifs at h with hzx; exact ⟨Ne.symm hzx, h⟩

private lemma occursFree_binEx_eq_true {v₁ v₂ x : ℕ} {f₀ f₁ tail : CondFormula}
    (h : (binEx v₁ v₂ f₀ f₁ tail).occursFree x = true) :
    x ≠ v₁ ∧ x ≠ v₂ ∧
      (f₀.occursFree x = true ∨ f₁.occursFree x = true ∨ tail.occursFree x = true) := by
  rcases occursFree_ex_eq_true h with ⟨hne1, h⟩
  rw [CondFormula.occursFree_and, Bool.or_eq_true, occursFree_NForm, beq_iff_eq] at h
  rcases h with rfl | h; · exact absurd rfl hne1
  rcases occursFree_ex_eq_true h with ⟨hne2, h⟩
  rw [CondFormula.occursFree_and, Bool.or_eq_true, occursFree_NForm, beq_iff_eq] at h
  rcases h with rfl | h; · exact absurd rfl hne2
  rw [CondFormula.occursFree_and, CondFormula.occursFree_and, Bool.or_eq_true,
    Bool.or_eq_true] at h
  exact ⟨hne1, hne2, h⟩

private lemma occursFree_termEvalForm_imp {V : Type*} {B : ℕ} {varMap : V → ℕ} {k : ℕ}
    (t : Language.arithmetic.Term (V ⊕ Fin k)) (hB : termVarBound varMap t ≤ B)
    (outVar m x : ℕ) (h : (termEvalForm B varMap t outVar m).occursFree x = true) :
    x = outVar ∨ x < B ∨ ∃ i : Fin k, x = B + 2 * i.val := by
  induction t generalizing outVar m with
  | var s =>
    rcases s with v | i <;>
      simp only [termEvalForm, occursFree_equivForm, Bool.or_eq_true, beq_iff_eq] at h
    · exact h.elim (fun e ↦ Or.inr (Or.inl (e ▸ Nat.lt_of_succ_le hB))) fun ho ↦ Or.inl ho.symm
    · exact h.elim (fun hi ↦ Or.inr (Or.inr ⟨i, hi.symm⟩)) fun ho ↦ Or.inl ho.symm
  | func f _ ih =>
    rcases f with f | f; · cases f with
      | zero => simp only [termEvalForm, occursFree_ZForm, beq_iff_eq] at h; exact Or.inl h.symm
      | one =>
        rcases occursFree_ex_eq_true h with ⟨hne, h⟩
        simp only [CondFormula.occursFree_and, occursFree_NForm, occursFree_ZForm,
          occursFree_SForm, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with e | e | e | ho
        exacts [absurd e.symm hne, absurd e.symm hne, absurd e.symm hne, Or.inl ho.symm]
      | add | mul =>
        rcases occursFree_binEx_eq_true h with ⟨hne1, hne2, h0 | h1 | htail⟩
        · exact (ih 0 (le_trans (Nat.le_max_left _ _) hB) _ _ h0).elim
            (fun e ↦ absurd e hne1) Or.inr
        · exact (ih 1 (le_trans (Nat.le_max_right _ _) hB) _ _ h1).elim
            (fun e ↦ absurd e hne2) Or.inr
        · simp only [occursFree_AAtom, occursFree_MAtom, Bool.or_eq_true, beq_iff_eq] at htail
          rcases htail with (e | e) | ho
          exacts [absurd e.symm hne1, absurd e.symm hne2, Or.inl ho.symm]
    · exact f.elim

private lemma occursFree_boundedFormulaTrans_imp {V : Type*} {B : ℕ} {varMap : V → ℕ} :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula V k),
      formulaVarBound varMap φ ≤ B → ∀ x : ℕ,
      (boundedFormulaTrans B varMap φ).occursFree x = true →
      x < B ∨ ∃ i : Fin k, x = B + 2 * i.val
  | _, .falsum, _, _, h => by simp [boundedFormulaTrans] at h
  | _, .equal t₁ t₂, hB, x, h => by
    rcases occursFree_binEx_eq_true h with ⟨hne1, hne2, ht1 | ht2 | htail⟩
    · exact (occursFree_termEvalForm_imp t₁ (le_trans (Nat.le_max_left _ _) hB) _ _ x ht1).elim
        (fun e ↦ absurd e hne1) id
    · exact (occursFree_termEvalForm_imp t₂ (le_trans (Nat.le_max_right _ _) hB) _ _ x ht2).elim
        (fun e ↦ absurd e hne2) id
    · simp only [occursFree_equivForm, Bool.or_eq_true, beq_iff_eq] at htail
      exact htail.elim (fun e ↦ absurd e.symm hne1) fun e ↦ absurd e.symm hne2
  | _, .rel (.inl r) _, _, _, _ => r.elim
  | _, .rel (.inr .le) ts, hB, x, h => by
    rcases occursFree_binEx_eq_true h with ⟨hne1, hne2, ht0 | ht1 | htail⟩
    · exact (occursFree_termEvalForm_imp (ts 0) (le_trans (Nat.le_max_left _ _) hB)
        _ _ x ht0).elim (fun e ↦ absurd e hne1) id
    · exact (occursFree_termEvalForm_imp (ts 1) (le_trans (Nat.le_max_right _ _) hB)
        _ _ x ht1).elim (fun e ↦ absurd e hne2) id
    · simp only [CondFormula.occursFree_or, occursFree_ltForm, occursFree_equivForm,
        Bool.or_eq_true, beq_iff_eq] at htail
      rcases htail with (e | e) | (e | e)
      all_goals first | exact absurd e.symm hne1 | exact absurd e.symm hne2
  | _, .imp φ₁ φ₂, hB, x, h => by
    rw [boundedFormulaTrans, CondFormula.occursFree_imp, Bool.or_eq_true] at h
    exact h.elim
      (occursFree_boundedFormulaTrans_imp φ₁ (le_trans (Nat.le_max_left _ _) hB) x)
      (occursFree_boundedFormulaTrans_imp φ₂ (le_trans (Nat.le_max_right _ _) hB) x)
  | k, .all φ, hB, x, h => by
    rw [boundedFormulaTrans, CondFormula.occursFree_all] at h; split_ifs at h with hzx
    rw [CondFormula.occursFree_imp, Bool.or_eq_true, occursFree_NForm, beq_iff_eq] at h
    rcases h with e | h; · exact absurd e hzx
    rcases occursFree_boundedFormulaTrans_imp φ hB x h with hlt | ⟨i, rfl⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
        fun heq ↦ hzx (by omega)⟩, rfl⟩

/-- The translation of any closed arithmetic sentence has no free variables. -/
@[simp] theorem occursFree_arithSentenceTrans (α : Language.arithmetic.Sentence) (x : ℕ) :
    (arithSentenceTrans α).occursFree x = false := by
  by_contra h; simp only [Bool.not_eq_false] at h
  rcases occursFree_boundedFormulaTrans_imp α (by rw [formulaVarBound_empty]) x h with
    hlt | ⟨i, _⟩
  exacts [Nat.not_lt_zero x hlt, Fin.elim0 i]

/-- Every variable occurring free in `arithFormulaTrans α` is strictly below `freeVarBound α`. -/
theorem occursFree_arithFormulaTrans_of_ge (α : Language.arithmetic.Formula ℕ) {x : ℕ}
    (hx : freeVarBound α ≤ x) : (arithFormulaTrans α).occursFree x = false := by
  by_contra h; simp only [Bool.not_eq_false] at h
  rcases occursFree_boundedFormulaTrans_imp α le_rfl x h with hlt | ⟨i, _⟩
  exacts [Nat.not_lt.mpr hx hlt, Fin.elim0 i]

private lemma usesOnlyPreds_termEvalForm {V : Type*} (B : ℕ) (varMap : V → ℕ) {k : ℕ}
    (t : Language.arithmetic.Term (V ⊕ Fin k)) (outVar m : ℕ) :
    (termEvalForm B varMap t outVar m).UsesOnlyPreds {(1, 0), (3, 0), (3, 1)} := by
  induction t generalizing outVar m with
  | var s => rcases s with _ | _ <;> simp [termEvalForm]
  | func f _ ih => rcases f with f | f; · cases f <;> simp [termEvalForm, ih]
                   · exact f.elim

private lemma usesOnlyPreds_boundedFormulaTrans {V : Type*} (B : ℕ) (varMap : V → ℕ) :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula V k),
      (boundedFormulaTrans B varMap φ).UsesOnlyPreds {(1, 0), (3, 0), (3, 1)}
  | _, .falsum => by simp [boundedFormulaTrans]
  | _, .equal _ _ | _, .rel (.inr .le) _ => by
    simp [boundedFormulaTrans, usesOnlyPreds_termEvalForm]
  | _, .rel (.inl r) _ => r.elim
  | _, .imp φ₁ φ₂ => by
    simp [boundedFormulaTrans, usesOnlyPreds_boundedFormulaTrans B varMap φ₁,
      usesOnlyPreds_boundedFormulaTrans B varMap φ₂]
  | _, .all φ => by simp [boundedFormulaTrans, usesOnlyPreds_boundedFormulaTrans B varMap φ]

/-- `arithFormulaTrans α` uses only the predicates $F^1 = (1, 0)$, $A^3 = (3, 0)$, and
$M^3 = (3, 1)$. -/
theorem usesOnlyPreds_arithFormulaTrans (α : Language.arithmetic.Formula ℕ) :
    (arithFormulaTrans α).UsesOnlyPreds {(1, 0), (3, 0), (3, 1)} :=
  usesOnlyPreds_boundedFormulaTrans (freeVarBound α) id α

/-- `arithSentenceTrans α` uses only the predicates $F^1 = (1, 0)$, $A^3 = (3, 0)$, and
$M^3 = (3, 1)$. -/
theorem usesOnlyPreds_arithSentenceTrans (α : Language.arithmetic.Sentence) :
    (arithSentenceTrans α).UsesOnlyPreds {(1, 0), (3, 0), (3, 1)} :=
  usesOnlyPreds_boundedFormulaTrans 0 Empty.elim α

/-! ### 2. Semantic Truth Preservation and Corollary 3 -/

private def ElemRepresents {M : SelectionStructure.{u, v}} (hF : M.frame.IsWeaklyStalnakerian)
    {w : M.frame.World} (σ : NwQuot hF w ≃o ℕ) (a : M.frame.Domain) (n : ℕ) : Prop :=
  ∃ ha : a ∈ NwSet M w, σ (nwQuotMk hF w ⟨a, ha⟩) = n

private lemma exists_elemRepresents {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World} (σ : NwQuot hF w ≃o ℕ) (n : ℕ) :
    ∃ a : NwSet M w, σ (nwQuotMk hF w a) = n := by
  rcases exists_nwQuotMk_eq hF w (σ.symm n) with ⟨a, ha⟩
  exact ⟨a, by rw [ha, σ.apply_symm_apply]⟩

private lemma satisfies_NForm_update_self {M : SelectionStructure.{u, v}} {w : M.frame.World}
    (h : ℕ → M.frame.Domain) (z : ℕ) {a : M.frame.Domain} (haD : a ∈ M.frame.localDomain w) :
    (NForm z).Satisfies M w (Function.update h z a) ↔ a ∈ NwSet M w := by
  have hz : Function.update h z a z = a := Function.update_self z a h
  simpa [hz] using satisfies_NForm_iff_mem_NwSet (M := M) (w := w)
    (g := Function.update h z a) (x := z) (hz.symm ▸ haD)

private lemma satisfies_binTerm_iff {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World} (σ : NwQuot hF w ≃o ℕ)
    {v₁ v₂ : ℕ} (hv12 : v₁ ≠ v₂) {h : ℕ → M.frame.Domain} (c : NwSet M w)
    (f₀ f₁ atomForm : CondFormula) (val₀ val₁ : ℕ) (op : ℕ → ℕ → ℕ)
    (ih₀ : ∀ h' : ℕ → M.frame.Domain, (∀ y, y ≠ v₁ → y ≠ v₂ → h' y = h y) →
      ∀ h₁ : h' v₁ ∈ NwSet M w, f₀.Satisfies M w h' ↔ val₀ = σ (nwQuotMk hF w ⟨h' v₁, h₁⟩))
    (ih₁ : ∀ h' : ℕ → M.frame.Domain, (∀ y, y ≠ v₁ → y ≠ v₂ → h' y = h y) →
      ∀ h₂ : h' v₂ ∈ NwSet M w, f₁.Satisfies M w h' ↔ val₁ = σ (nwQuotMk hF w ⟨h' v₂, h₂⟩))
    (hOp : ∀ a₁ a₂ : NwSet M w,
      atomForm.Satisfies M w (Function.update (Function.update h v₁ a₁.1) v₂ a₂.1) ↔
        op (σ (nwQuotMk hF w a₁)) (σ (nwQuotMk hF w a₂)) = σ (nwQuotMk hF w c)) :
    (binEx v₁ v₂ f₀ f₁ atomForm).Satisfies M w h ↔ op val₀ val₁ = σ (nwQuotMk hF w c) := by
  have step : ∀ a₁ a₂ : NwSet M w,
      let h₂ := Function.update (Function.update h v₁ a₁.1) v₂ a₂.1
      (f₀.Satisfies M w h₂ ∧ f₁.Satisfies M w h₂ ∧ atomForm.Satisfies M w h₂) ↔
        (val₀ = σ (nwQuotMk hF w a₁) ∧ val₁ = σ (nwQuotMk hF w a₂) ∧
          op (σ (nwQuotMk hF w a₁)) (σ (nwQuotMk hF w a₂)) = σ (nwQuotMk hF w c)) := by
    intro a₁ a₂ h₂
    have h1 : h₂ v₁ = a₁.1 := by simp [h₂, hv12]
    have h2 : h₂ v₂ = a₂.1 := by simp [h₂]
    have hk : ∀ y, y ≠ v₁ → y ≠ v₂ → h₂ y = h y := fun y n1 n2 ↦ by simp [h₂, n1, n2]
    have e0 := ih₀ h₂ hk (h1.symm ▸ a₁.2); have e1 := ih₁ h₂ hk (h2.symm ▸ a₂.2)
    rw [show (⟨h₂ v₁, h1.symm ▸ a₁.2⟩ : NwSet M w) = a₁ from Subtype.ext h1] at e0
    rw [show (⟨h₂ v₂, h2.symm ▸ a₂.2⟩ : NwSet M w) = a₂ from Subtype.ext h2] at e1
    exact and_congr e0 (and_congr e1 (hOp a₁ a₂))
  simp only [CondFormula.satisfies_ex, CondFormula.satisfies_and]
  refine ⟨fun ⟨a₁, ha₁D, hN₁, a₂, ha₂D, hN₂, hs⟩ ↦ ?_, fun hop ↦ ?_⟩
  · have ha₁N := (satisfies_NForm_update_self h v₁ ha₁D).mp hN₁
    have ha₂N := (satisfies_NForm_update_self (Function.update h v₁ a₁) v₂ ha₂D).mp hN₂
    rcases (step ⟨a₁, ha₁N⟩ ⟨a₂, ha₂N⟩).mp hs with ⟨r0, r1, rop⟩; rw [r0, r1, rop]
  · rcases exists_elemRepresents hF σ val₀ with ⟨a₁, ha₁⟩
    rcases exists_elemRepresents hF σ val₁ with ⟨a₂, ha₂⟩
    have d₁ := NwSet_subset_localDomain M w a₁.2
    have d₂ := NwSet_subset_localDomain M w a₂.2
    exact ⟨a₁.1, d₁, (satisfies_NForm_update_self h v₁ d₁).mpr a₁.2,
      a₂.1, d₂, (satisfies_NForm_update_self _ v₂ d₂).mpr a₂.2,
      (step a₁ a₂).mpr ⟨ha₁.symm, ha₂.symm, by rw [ha₁, ha₂, hop]⟩⟩

private lemma satisfies_termEvalForm_iff {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (σ : NwQuot hF w ≃o ℕ) {B : ℕ} {V : Type*}
    {varMap : V → ℕ} {k : ℕ} (t : Language.arithmetic.Term (V ⊕ Fin k))
    (hB : termVarBound varMap t ≤ B) {g : V → ℕ} {xs : Fin k → ℕ}
    {h : ℕ → M.frame.Domain} (outVar m : ℕ)
    (hv : ∀ x : V, varMap x < B → ElemRepresents hF σ (h (varMap x)) (g x))
    (hbv : ∀ i : Fin k, ElemRepresents hF σ (h (B + 2 * i.val)) (xs i))
    (hout : outVar < B + 2 * m + 1) (hb : h outVar ∈ NwSet M w) :
    (termEvalForm B varMap t outVar m).Satisfies M w h ↔
      Term.realize (Sum.elim g xs) t = σ (nwQuotMk hF w ⟨h outVar, hb⟩) := by
  induction t generalizing h outVar m with
  | var s =>
    rcases s with x | i
    · rcases hv x (Nat.lt_of_succ_le hB) with ⟨hxN, hx_eq⟩
      rw [termEvalForm, satisfies_equivForm_iff_domEquiv (NwSet_subset_localDomain M w hxN)
        (NwSet_subset_localDomain M w hb), ← nwQuotMk_eq_iff hF w ⟨h (varMap x), hxN⟩
        ⟨h outVar, hb⟩, ← σ.eq_iff_eq, hx_eq]; rfl
    · rcases hbv i with ⟨hiN, hi_eq⟩
      rw [termEvalForm, satisfies_equivForm_iff_domEquiv (NwSet_subset_localDomain M w hiN)
        (NwSet_subset_localDomain M w hb), ← nwQuotMk_eq_iff hF w ⟨h (B + 2 * i.val), hiN⟩
        ⟨h outVar, hb⟩, ← σ.eq_iff_eq, hi_eq]; rfl
  | func f ts ih =>
    have hbD := NwSet_subset_localDomain M w hb
    rcases f with f | f; · cases f with
      | zero =>
        rw [termEvalForm, satisfies_ZForm_iff_mem_ZwSet hbD,
          mem_ZwSet_iff_apply_eq_zero hF σ ⟨h outVar, hb⟩, eq_comm]; rfl
      | one =>
        set z := B + 2 * m + 1; have hoz : outVar ≠ z := by omega
        change (CondFormula.ex z ((NForm z).and ((ZForm z).and (SForm z outVar)))).Satisfies
          M w h ↔ 1 = σ (nwQuotMk hF w ⟨h outVar, hb⟩)
        rw [CondFormula.satisfies_ex]
        refine ⟨fun ⟨a, haD, hsat⟩ ↦ ?_, fun hone ↦ ?_⟩
        · rw [CondFormula.satisfies_and, CondFormula.satisfies_and] at hsat
          have hz_s : Function.update h z a z = a := Function.update_self z a h
          have hz_o : Function.update h z a outVar = h outVar := Function.update_of_ne hoz a h
          have haN := (satisfies_NForm_update_self h z haD).mp hsat.1
          have haZ := (satisfies_ZForm_iff_mem_ZwSet (hz_s.symm ▸ haD)).mp hsat.2.1
          have hS := (satisfies_SForm_iff_SwRel (hz_s.symm ▸ haD) (hz_o.symm ▸ hbD)).mp hsat.2.2
          rw [hz_s] at haZ; rw [hz_s, hz_o] at hS
          have := (mem_ZwSet_iff_apply_eq_zero hF σ ⟨a, haN⟩).mp haZ
          have := (swRel_iff_succ hF σ ⟨a, haN⟩ ⟨h outVar, hb⟩).mp hS; omega
        · rcases exists_elemRepresents hF σ 0 with ⟨a, ha0⟩
          have haD := NwSet_subset_localDomain M w a.2
          have hz_s : Function.update h z a.1 z = a.1 := Function.update_self z a.1 h
          have hz_o : Function.update h z a.1 outVar = h outVar := Function.update_of_ne hoz a.1 h
          refine ⟨a.1, haD, ?_⟩
          rw [CondFormula.satisfies_and, CondFormula.satisfies_and,
            satisfies_NForm_update_self h z haD, satisfies_ZForm_iff_mem_ZwSet (hz_s.symm ▸ haD),
            satisfies_SForm_iff_SwRel (hz_s.symm ▸ haD) (hz_o.symm ▸ hbD), hz_s, hz_o]
          exact ⟨a.2, (mem_ZwSet_iff_apply_eq_zero hF σ a).mpr ha0,
            (swRel_iff_succ hF σ a ⟨h outVar, hb⟩).mpr (by omega)⟩
      | add =>
        set v₁ := B + 2 * m + 1; set v₂ := B + 2 * (m + 1) + 1
        refine satisfies_binTerm_iff hF σ (by omega) ⟨h outVar, hb⟩ _ _ _ _ _ (· + ·)
          (fun h' hk h₁ ↦ ih 0 (le_trans (Nat.le_max_left _ _) hB) v₁ (m + 2)
            (fun x hx ↦ hk (varMap x) (by omega) (by omega) ▸ hv x hx)
            (fun i ↦ hk (B + 2 * i.val) (by omega) (by omega) ▸ hbv i) (by omega) h₁)
          (fun h' hk h₂ ↦ ih 1 (le_trans (Nat.le_max_right _ _) hB) v₂ (m + 2)
            (fun x hx ↦ hk (varMap x) (by omega) (by omega) ▸ hv x hx)
            (fun i ↦ hk (B + 2 * i.val) (by omega) (by omega) ▸ hbv i) (by omega) h₂)
          fun a₁ a₂ ↦ ?_
        have h1 : Function.update (Function.update h v₁ a₁.1) v₂ a₂.1 v₁ = a₁.1 := by
          simp [show v₁ ≠ v₂ by omega]
        have h2 : Function.update (Function.update h v₁ a₁.1) v₂ a₂.1 v₂ = a₂.1 := by simp
        have ho : Function.update (Function.update h v₁ a₁.1) v₂ a₂.1 outVar = h outVar := by
          simp [show outVar ≠ v₁ by omega, show outVar ≠ v₂ by omega]
        rw [satisfies_AAtom_iff_AwRel (h1.symm ▸ NwSet_subset_localDomain M w a₁.2)
          (h2.symm ▸ NwSet_subset_localDomain M w a₂.2) (ho.symm ▸ hbD), h1, h2, ho]
        exact awRel_iff_add hF hAx σ a₁ a₂ ⟨h outVar, hb⟩
      | mul =>
        set v₁ := B + 2 * m + 1; set v₂ := B + 2 * (m + 1) + 1
        refine satisfies_binTerm_iff hF σ (by omega) ⟨h outVar, hb⟩ _ _ _ _ _ (· * ·)
          (fun h' hk h₁ ↦ ih 0 (le_trans (Nat.le_max_left _ _) hB) v₁ (m + 2)
            (fun x hx ↦ hk (varMap x) (by omega) (by omega) ▸ hv x hx)
            (fun i ↦ hk (B + 2 * i.val) (by omega) (by omega) ▸ hbv i) (by omega) h₁)
          (fun h' hk h₂ ↦ ih 1 (le_trans (Nat.le_max_right _ _) hB) v₂ (m + 2)
            (fun x hx ↦ hk (varMap x) (by omega) (by omega) ▸ hv x hx)
            (fun i ↦ hk (B + 2 * i.val) (by omega) (by omega) ▸ hbv i) (by omega) h₂)
          fun a₁ a₂ ↦ ?_
        have h1 : Function.update (Function.update h v₁ a₁.1) v₂ a₂.1 v₁ = a₁.1 := by
          simp [show v₁ ≠ v₂ by omega]
        have h2 : Function.update (Function.update h v₁ a₁.1) v₂ a₂.1 v₂ = a₂.1 := by simp
        have ho : Function.update (Function.update h v₁ a₁.1) v₂ a₂.1 outVar = h outVar := by
          simp [show outVar ≠ v₁ by omega, show outVar ≠ v₂ by omega]
        rw [satisfies_MAtom_iff_MwRel (h1.symm ▸ NwSet_subset_localDomain M w a₁.2)
          (h2.symm ▸ NwSet_subset_localDomain M w a₂.2) (ho.symm ▸ hbD), h1, h2, ho]
        exact mwRel_iff_mul hF hAx σ a₁ a₂ ⟨h outVar, hb⟩
    · exact f.elim

private lemma satisfies_binRel_iff {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (σ : NwQuot hF w ≃o ℕ) {B : ℕ} {V : Type*}
    {varMap : V → ℕ} {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (V ⊕ Fin k))
    (ht₁ : termVarBound varMap t₁ ≤ B) (ht₂ : termVarBound varMap t₂ ≤ B)
    {g : V → ℕ} {xs : Fin k → ℕ} {h : ℕ → M.frame.Domain}
    (hv : ∀ x : V, varMap x < B → ElemRepresents hF σ (h (varMap x)) (g x))
    (hbv : ∀ i : Fin k, ElemRepresents hF σ (h (B + 2 * i.val)) (xs i))
    (relForm : CondFormula) (relNat : ℕ → ℕ → Prop)
    (hRel : ∀ a₁ a₂ : NwSet M w,
      relForm.Satisfies M w (Function.update (Function.update h (B + 1) a₁.1) (B + 3) a₂.1) ↔
        relNat (σ (nwQuotMk hF w a₁)) (σ (nwQuotMk hF w a₂))) :
    relNat (Term.realize (Sum.elim g xs) t₁) (Term.realize (Sum.elim g xs) t₂) ↔
      (binEx (B + 1) (B + 3) (termEvalForm B varMap t₁ (B + 1) 2)
        (termEvalForm B varMap t₂ (B + 3) 2) relForm).Satisfies M w h := by
  have step : ∀ a₁ a₂ : NwSet M w,
      let h₂ := Function.update (Function.update h (B + 1) a₁.1) (B + 3) a₂.1
      ((termEvalForm B varMap t₁ (B + 1) 2).Satisfies M w h₂ ∧
        (termEvalForm B varMap t₂ (B + 3) 2).Satisfies M w h₂ ∧
        relForm.Satisfies M w h₂) ↔
        (Term.realize (Sum.elim g xs) t₁ = σ (nwQuotMk hF w a₁) ∧
          Term.realize (Sum.elim g xs) t₂ = σ (nwQuotMk hF w a₂) ∧
          relNat (σ (nwQuotMk hF w a₁)) (σ (nwQuotMk hF w a₂))) := by
    intro a₁ a₂ h₂
    have h1 : h₂ (B + 1) = a₁.1 := by
      dsimp only [h₂]; rw [Function.update_of_ne (by omega), Function.update_self]
    have h2 : h₂ (B + 3) = a₂.1 := Function.update_self _ _ _
    have hv' : ∀ x : V, varMap x < B → ElemRepresents hF σ (h₂ (varMap x)) (g x) := fun x hx ↦ by
      dsimp only [h₂]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hv x hx
    have hbv' : ∀ i : Fin k, ElemRepresents hF σ (h₂ (B + 2 * i.val)) (xs i) := fun i ↦ by
      dsimp only [h₂]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hbv i
    have e1 := satisfies_termEvalForm_iff hF hAx σ t₁ ht₁ (B + 1) 2 hv' hbv' (by omega)
      (h1.symm ▸ a₁.2)
    have e2 := satisfies_termEvalForm_iff hF hAx σ t₂ ht₂ (B + 3) 2 hv' hbv' (by omega)
      (h2.symm ▸ a₂.2)
    rw [show (⟨h₂ (B + 1), h1.symm ▸ a₁.2⟩ : NwSet M w) = a₁ from Subtype.ext h1] at e1
    rw [show (⟨h₂ (B + 3), h2.symm ▸ a₂.2⟩ : NwSet M w) = a₂ from Subtype.ext h2] at e2
    exact and_congr e1 (and_congr e2 (hRel a₁ a₂))
  simp only [CondFormula.satisfies_ex, CondFormula.satisfies_and]
  refine ⟨fun hr ↦ ?_, fun ⟨a₁, ha₁D, hN₁, a₂, ha₂D, hN₂, hs⟩ ↦ ?_⟩
  · rcases exists_elemRepresents hF σ (Term.realize (Sum.elim g xs) t₁) with ⟨a₁, ha₁⟩
    rcases exists_elemRepresents hF σ (Term.realize (Sum.elim g xs) t₂) with ⟨a₂, ha₂⟩
    have d₁ := NwSet_subset_localDomain M w a₁.2
    have d₂ := NwSet_subset_localDomain M w a₂.2
    exact ⟨a₁.1, d₁, (satisfies_NForm_update_self h (B + 1) d₁).mpr a₁.2,
      a₂.1, d₂, (satisfies_NForm_update_self _ (B + 3) d₂).mpr a₂.2,
      (step a₁ a₂).mpr ⟨ha₁.symm, ha₂.symm, by rwa [ha₁, ha₂]⟩⟩
  · have ha₁N := (satisfies_NForm_update_self h (B + 1) ha₁D).mp hN₁
    have ha₂N := (satisfies_NForm_update_self (Function.update h (B + 1) a₁) (B + 3) ha₂D).mp hN₂
    rcases (step ⟨a₁, ha₁N⟩ ⟨a₂, ha₂N⟩).mp hs with ⟨r1, r2, rr⟩; rwa [r1, r2]

private lemma realize_boundedFormula_iff_satisfies {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (σ : NwQuot hF w ≃o ℕ) {B : ℕ} {V : Type*}
    {varMap : V → ℕ} :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula V k),
      formulaVarBound varMap φ ≤ B → ∀ {g : V → ℕ} {xs : Fin k → ℕ} {h : ℕ → M.frame.Domain},
      (∀ x : V, varMap x < B → ElemRepresents hF σ (h (varMap x)) (g x)) →
      (∀ i : Fin k, ElemRepresents hF σ (h (B + 2 * i.val)) (xs i)) →
      (φ.Realize g xs ↔ (boundedFormulaTrans B varMap φ).Satisfies M w h)
  | _, .falsum, _, _, _, _, _, _ => by simp [boundedFormulaTrans, BoundedFormula.Realize]
  | _, .equal t₁ t₂, hB, _, _, h, hv, hbv => by
    rw [BoundedFormula.Realize, boundedFormulaTrans]
    refine satisfies_binRel_iff hF hAx σ t₁ t₂ (le_trans (Nat.le_max_left _ _) hB)
      (le_trans (Nat.le_max_right _ _) hB) hv hbv _ (· = ·) fun a₁ a₂ ↦ ?_
    have h1 : Function.update (Function.update h (B + 1) a₁.1) (B + 3) a₂.1 (B + 1) = a₁.1 := by
      rw [Function.update_of_ne (by omega), Function.update_self]
    have h2 : Function.update (Function.update h (B + 1) a₁.1) (B + 3) a₂.1 (B + 3) = a₂.1 :=
      Function.update_self _ _ _
    rw [satisfies_equivForm_iff_domEquiv (h1.symm ▸ NwSet_subset_localDomain M w a₁.2)
      (h2.symm ▸ NwSet_subset_localDomain M w a₂.2), h1, h2, ← nwQuotMk_eq_iff hF w a₁ a₂,
      ← σ.eq_iff_eq]
  | _, .rel (.inl r) _, _, _, _, _, _, _ => r.elim
  | _, .rel (.inr .le) ts, hB, g, xs, h, hv, hbv => by
    dsimp only [boundedFormulaTrans]
    change Term.realize (Sum.elim g xs) (ts 0) ≤ Term.realize (Sum.elim g xs) (ts 1) ↔ _
    refine satisfies_binRel_iff hF hAx σ (ts 0) (ts 1) (le_trans (Nat.le_max_left _ _) hB)
      (le_trans (Nat.le_max_right _ _) hB) hv hbv _ (· ≤ ·) fun a₁ a₂ ↦ ?_
    have h1 : Function.update (Function.update h (B + 1) a₁.1) (B + 3) a₂.1 (B + 1) = a₁.1 := by
      rw [Function.update_of_ne (by omega), Function.update_self]
    have h2 : Function.update (Function.update h (B + 1) a₁.1) (B + 3) a₂.1 (B + 3) = a₂.1 :=
      Function.update_self _ _ _
    rw [CondFormula.satisfies_or,
      satisfies_ltForm_iff_domLt (h1.symm ▸ NwSet_subset_localDomain M w a₁.2)
        (h2.symm ▸ NwSet_subset_localDomain M w a₂.2),
      satisfies_equivForm_iff_domEquiv (h1.symm ▸ NwSet_subset_localDomain M w a₁.2)
        (h2.symm ▸ NwSet_subset_localDomain M w a₂.2),
      h1, h2, Or.comm, ← nwQuotMk_le_iff hF w a₁ a₂, ← σ.le_iff_le]
  | _, .imp φ₁ φ₂, hB, _, _, _, hv, hbv => by
    simp only [BoundedFormula.Realize, boundedFormulaTrans, CondFormula.satisfies_imp]
    exact imp_congr
      (realize_boundedFormula_iff_satisfies hF hAx σ φ₁
        (le_trans (Nat.le_max_left _ _) hB) hv hbv)
      (realize_boundedFormula_iff_satisfies hF hAx σ φ₂
        (le_trans (Nat.le_max_right _ _) hB) hv hbv)
  | k, .all φ, hB, g, xs, h, hv, hbv => by
    set z := B + 2 * k
    simp only [BoundedFormula.Realize, boundedFormulaTrans, CondFormula.satisfies_all,
      CondFormula.satisfies_imp]
    have hstep : ∀ a : NwSet M w,
        φ.Realize g (Fin.snoc xs (σ (nwQuotMk hF w a))) ↔
          (boundedFormulaTrans B varMap φ).Satisfies M w (Function.update h z a.1) := fun a ↦ by
      refine realize_boundedFormula_iff_satisfies hF hAx σ φ hB
        (fun x hx ↦ by rw [Function.update_of_ne (by omega)]; exact hv x hx) fun i ↦ ?_
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp i.isLt) with hik | hik
      · rw [show i = Fin.last k from Fin.ext hik, Fin.snoc_last]
        exact ⟨by simp [z, a.2], by simp [z]⟩
      · let i₀ : Fin k := ⟨i.val, hik⟩
        rw [show i = i₀.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        change ElemRepresents hF σ (Function.update h z a.1 (B + 2 * i₀.val)) (xs i₀)
        rw [Function.update_of_ne (by omega)]; exact hbv i₀
    refine ⟨fun hall a haD hNa ↦ ?_, fun hsat n ↦ ?_⟩
    · exact (hstep ⟨a, (satisfies_NForm_update_self h z haD).mp hNa⟩).mp (hall _)
    · rcases exists_elemRepresents hF σ n with ⟨a, ha⟩
      have haD := NwSet_subset_localDomain M w a.2
      exact ha ▸ (hstep a).mpr (hsat a.1 haD ((satisfies_NForm_update_self h z haD).mpr a.2))

/-- In any weakly Stalnakerian model satisfying `axConj` at world `w`, if `σ : NwQuot hF w ≃o ℕ`
is an order isomorphism, `g : ℕ → ℕ` is a variable assignment on `ℕ`, and
`ρ : NwQuot hF w → NwSet M w` selects a representative of each equivalence class
(`nwQuotMk hF w (ρ q) = q`), then for every arithmetic formula
`α : Language.arithmetic.Formula ℕ`,
$\mathbb{N}, g \vDash \alpha \iff
\mathcal{M}, w, \rho \circ \sigma^{-1} \circ g \Vdash \alpha^*$. -/
theorem realize_iff_satisfies_arithFormulaTrans {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (σ : NwQuot hF w ≃o ℕ) (g : ℕ → ℕ)
    (ρ : NwQuot hF w → NwSet M w) (hρ : ∀ q, nwQuotMk hF w (ρ q) = q)
    (α : Language.arithmetic.Formula ℕ) :
    α.Realize g ↔ (arithFormulaTrans α).Satisfies M w (fun x ↦ (ρ (σ.symm (g x))).1) := by
  rw [Formula.Realize, arithFormulaTrans_def]
  refine realize_boundedFormula_iff_satisfies hF hAx σ α le_rfl (fun x _ ↦ ?_) fun i ↦ Fin.elim0 i
  exact ⟨(ρ (σ.symm (g x))).2, by dsimp only [id]; rw [Subtype.eta, hρ, σ.apply_symm_apply]⟩

/-- Truth preservation for closed sentences `α : Language.arithmetic.Sentence` under any variable
assignment `h : ℕ → M.frame.Domain`. -/
theorem models_nat_iff_satisfies_arithSentenceTrans {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (α : Language.arithmetic.Sentence)
    (h : ℕ → M.frame.Domain) :
    (ℕ ⊨ α) ↔ (arithSentenceTrans α).Satisfies M w h := by
  let σ := nwQuotOrderIsoNat hF (worldSatisfies_axZeroSuccPred_of_axConj hAx)
  rw [Sentence.Realize, Formula.Realize, arithSentenceTrans_def]
  exact realize_boundedFormula_iff_satisfies hF hAx σ α (by rw [formulaVarBound_empty])
    (fun e _ ↦ e.elim) fun i ↦ Fin.elim0 i

/-- World-satisfaction equivalence for closed sentences `α : Language.arithmetic.Sentence`:
$\mathbb{N} \vDash \alpha \iff \mathcal{M}, w \Vdash \alpha^*$. -/
theorem models_nat_iff_worldSatisfies_arithSentenceTrans {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (α : Language.arithmetic.Sentence) :
    (ℕ ⊨ α) ↔ (arithSentenceTrans α).WorldSatisfies M w := by
  rw [CondFormula.worldSatisfies_iff]
  exact ⟨fun hm h ↦ (models_nat_iff_satisfies_arithSentenceTrans hF hAx α h).mp hm,
    fun hw ↦ (models_nat_iff_satisfies_arithSentenceTrans hF hAx α
      (fun _ ↦ M.frame.nonemptyDomain.some)).mpr (hw _)⟩

/-! ### 3. Open-Formula Relativization and Boundary Witness -/

/-- Universal `NForm`-relativized closure over variables `0, …, n - 1`: restricts each variable
`v < n` to `M.frame.localDomain w` and guards it by `NForm v` (`∀ v, N(v) → …`). -/
def closeFreeVarsN : ℕ → CondFormula → CondFormula
  | 0, φ => φ
  | n + 1, φ => .all n ((NForm n).imp (closeFreeVarsN n φ))

/-- Relativizes all free variables below `freeVarBound α` of `φ` to `NwSet` via universal
`NForm`-guarded quantification, ensuring soundness across variable-domain models where
`WorldSatisfies` quantifies over `M.frame.Domain`. -/
def relativizeFreeVars (α : Language.arithmetic.Formula ℕ) (φ : CondFormula) : CondFormula :=
  closeFreeVarsN (freeVarBound α) φ
theorem relativizeFreeVars_def (α : Language.arithmetic.Formula ℕ) (φ : CondFormula) :
    relativizeFreeVars α φ = closeFreeVarsN (freeVarBound α) φ := by rfl

private lemma occursFree_closeFreeVarsN (n : ℕ) (φ : CondFormula) (x : ℕ) :
    (closeFreeVarsN n φ).occursFree x = (decide (n ≤ x) && φ.occursFree x) := by
  induction n with
  | zero => simp [closeFreeVarsN]
  | succ n ih =>
    simp only [closeFreeVarsN, CondFormula.occursFree_all, CondFormula.occursFree_imp,
      occursFree_NForm, ih]
    split_ifs with hnx
    · subst hnx; simp
    · simp [beq_eq_false_iff_ne.mpr hnx, show (n ≤ x) ↔ (n + 1 ≤ x) by omega]

/-- Relativizing all free variables of `arithFormulaTrans α` yields a closed `CondFormula`. -/
@[simp] theorem occursFree_relativizeFreeVars_arithFormulaTrans
    (α : Language.arithmetic.Formula ℕ) (x : ℕ) :
    (relativizeFreeVars α (arithFormulaTrans α)).occursFree x = false := by
  rw [relativizeFreeVars_def, occursFree_closeFreeVarsN]
  by_cases hx : freeVarBound α ≤ x
  · simp [hx, occursFree_arithFormulaTrans_of_ge α hx]
  · simp [hx]

/-- `relativizeFreeVars α (arithFormulaTrans α)` uses only the predicates
$F^1 = (1, 0)$, $A^3 = (3, 0)$, and $M^3 = (3, 1)$. -/
theorem usesOnlyPreds_relativizeFreeVars_arithFormulaTrans
    (α : Language.arithmetic.Formula ℕ) :
    (relativizeFreeVars α (arithFormulaTrans α)).UsesOnlyPreds {(1, 0), (3, 0), (3, 1)} := by
  rw [relativizeFreeVars_def]
  have h := usesOnlyPreds_arithFormulaTrans α
  generalize freeVarBound α = n
  induction n with
  | zero => exact h
  | succ _ ih => simp [closeFreeVarsN, ih]

private lemma satisfies_closeFreeVarsN_iff {M : SelectionStructure.{u, v}} {w : M.frame.World}
    (n : ℕ) (φ : CondFormula) (h : ℕ → M.frame.Domain) :
    (closeFreeVarsN n φ).Satisfies M w h ↔
      ∀ f : ℕ → M.frame.Domain, (∀ x < n, f x ∈ NwSet M w) → (∀ x, n ≤ x → f x = h x) →
        φ.Satisfies M w f := by
  induction n generalizing h with
  | zero =>
    simp only [closeFreeVarsN, Nat.not_lt_zero, IsEmpty.forall_iff, Nat.zero_le, forall_const]
    exact ⟨fun hs f hf ↦ funext hf ▸ hs, fun hf ↦ hf h fun _ ↦ rfl⟩
  | succ k ih =>
    simp only [closeFreeVarsN, CondFormula.satisfies_all, CondFormula.satisfies_imp]
    refine ⟨fun hs f hfN hf_eq ↦ ?_, fun hf a haD hNa ↦ ?_⟩
    · have hfkN := hfN k (Nat.lt_succ_self k); have hfkD := NwSet_subset_localDomain M w hfkN
      refine (ih (Function.update h k (f k))).mp
        (hs (f k) hfkD ((satisfies_NForm_update_self h k hfkD).mpr hfkN)) f
        (fun x hx ↦ hfN x (Nat.lt_succ_of_lt hx)) fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx with rfl | hgt
      · simp
      · rw [Function.update_of_ne (by omega)]; exact hf_eq x hgt
    · have haN := (satisfies_NForm_update_self h k haD).mp hNa
      refine (ih (Function.update h k a)).mpr fun f hfN hf_eq ↦ hf f (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
        · exact hfN x hlt
        · rw [hf_eq x (le_refl x), Function.update_self]; exact haN
      · rw [hf_eq x (by omega), Function.update_of_ne (by omega)]

/-- Guarded open-formula truth preservation across all variable assignments `g : ℕ → ℕ`. -/
theorem forall_realize_iff_worldSatisfies_relativizeFreeVars {M : SelectionStructure.{u, v}}
    (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (hAx : axConj.WorldSatisfies M w) (α : Language.arithmetic.Formula ℕ) :
    (∀ g : ℕ → ℕ, α.Realize g) ↔
      (relativizeFreeVars α (arithFormulaTrans α)).WorldSatisfies M w := by
  let σ := nwQuotOrderIsoNat hF (worldSatisfies_axZeroSuccPred_of_axConj hAx)
  let ρ : NwQuot hF w → NwSet M w := fun q ↦ (exists_nwQuotMk_eq hF w q).choose
  have hρ : ∀ q, nwQuotMk hF w (ρ q) = q := fun q ↦ (exists_nwQuotMk_eq hF w q).choose_spec
  rw [CondFormula.worldSatisfies_iff, relativizeFreeVars_def]
  refine ⟨fun hall h ↦ (satisfies_closeFreeVarsN_iff _ _ h).mpr fun f hfN _ ↦ ?_, fun hsat g ↦ ?_⟩
  · let g : ℕ → ℕ := fun x ↦
      if hx : x < freeVarBound α then σ (nwQuotMk hF w ⟨f x, hfN x hx⟩) else 0
    rw [arithFormulaTrans_def]
    refine (realize_boundedFormula_iff_satisfies hF hAx σ α le_rfl (fun x hx ↦ ?_)
      fun i ↦ Fin.elim0 i).mp (hall g)
    have hx' : x < freeVarBound α := hx
    exact ⟨hfN x hx', by dsimp only [id, g]; simp [hx']⟩
  · let f : ℕ → M.frame.Domain := fun x ↦ (ρ (σ.symm (g x))).1
    have hf := (satisfies_closeFreeVarsN_iff _ _ f).mp (hsat f) f
      (fun x _ ↦ (ρ (σ.symm (g x))).2) fun _ _ ↦ rfl
    exact (realize_iff_satisfies_arithFormulaTrans hF hAx σ g ρ hρ α).mpr hf

/-- Canonical open arithmetic formula $x_0 = x_0$ with free variable `0`. -/
def openEqSelfFormula : Language.arithmetic.Formula ℕ :=
  (FirstOrder.Language.Term.var (Sum.inl 0)).bdEqual (.var (Sum.inl 0))
theorem openEqSelfFormula_def :
    openEqSelfFormula =
      (FirstOrder.Language.Term.var (Sum.inl 0)).bdEqual (.var (Sum.inl 0)) := by rfl

/-- `openEqSelfFormula` ($x_0 = x_0$) is valid in `ℕ` under every assignment `g : ℕ → ℕ`. -/
theorem realize_openEqSelfFormula (g : ℕ → ℕ) : openEqSelfFormula.Realize g := by rfl

/-- Whenever variable `0` fails to satisfy `NForm 0` under assignment `h` at `(M, w)`, the
unrelativized translation `arithFormulaTrans openEqSelfFormula` is refuted at `(M, w, h)`. -/
theorem not_satisfies_arithFormulaTrans_openEqSelfFormula {M : SelectionStructure.{u, v}}
    {w : M.frame.World} {h : ℕ → M.frame.Domain} (hn : ¬ (NForm 0).Satisfies M w h) :
    ¬ (arithFormulaTrans openEqSelfFormula).Satisfies M w h := by
  rw [arithFormulaTrans_def, openEqSelfFormula_def]
  have hB : freeVarBound ((Term.var (Sum.inl 0) : Language.arithmetic.Term (ℕ ⊕ Fin 0)).bdEqual
      (.var (Sum.inl 0))) = 1 := rfl
  rw [hB]; dsimp only [Term.bdEqual, boundedFormulaTrans, termEvalForm, binEx]
  simp only [CondFormula.satisfies_ex, CondFormula.satisfies_and]
  rintro ⟨a₁, _, _, a₂, _, _, heqv, _, _⟩
  rw [equivForm_def, CondFormula.satisfies_and] at heqv
  have h0 : Function.update (Function.update h 2 a₁) 4 a₂ 0 = h 0 := by simp
  exact hn (by rw [satisfies_NForm]; simpa [satisfies_NForm, h0] using heqv.1)

/-! ### 4. Primitive-Recursive Code Translation (`arithCodeToCondCode`) -/

private lemma primrec_FAtom : Primrec FAtom := by
  refine Primrec.encode_iff.mp ((primrec₂_condAtomCode.comp (.const 0)
    (Primrec.encode.comp (Primrec.list_cons.comp .id (.const [])))).of_eq fun x ↦ ?_)
  rw [encode_condFormula_eq, FAtom_def, ← condAtomCode_eq_encodeCondFormula]; rfl

private lemma primrec_ternAtom (idx : ℕ) (f : ℕ → ℕ → ℕ → CondFormula)
    (hf : ∀ x y z, f x y z = .atom 3 idx ![x, y, z]) :
    Primrec fun q : ℕ × ℕ × ℕ ↦ f q.1 q.2.1 q.2.2 := by
  have hl : Primrec fun q : ℕ × ℕ × ℕ ↦ Encodable.encode ([q.1, q.2.1, q.2.2] : List ℕ) :=
    Primrec.encode.comp (Primrec.list_cons.comp .fst (Primrec.list_cons.comp
      (Primrec.fst.comp .snd) (Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const []))))
  refine Primrec.encode_iff.mp ((primrec₂_condAtomCode.comp (.const idx) hl).of_eq fun q ↦ ?_)
  rw [encode_condFormula_eq, hf, ← condAtomCode_eq_encodeCondFormula]; rfl

private lemma primrec_NForm : Primrec NForm :=
  (primrec_condFormula_neg.comp
    (primrec₂_condFormula_cond.comp primrec_FAtom (.const CondFormula.bot))).of_eq fun x ↦ by
      rw [NForm_def, CondFormula.dia_def]

private lemma primrec₂_ltForm : Primrec₂ ltForm :=
  ((primrec₂_condFormula_and.comp (primrec_NForm.comp .fst)
    (primrec₂_condFormula_and.comp (primrec_NForm.comp .snd)
      (primrec₂_condFormula_cond.comp
        (primrec₂_condFormula_or.comp (primrec_FAtom.comp .fst) (primrec_FAtom.comp .snd))
        (primrec_condFormula_neg.comp (primrec_FAtom.comp .snd))))).of_eq
    fun p ↦ (ltForm_def p.1 p.2).symm).to₂

private lemma primrec₂_equivForm : Primrec₂ equivForm :=
  ((primrec₂_condFormula_and.comp (primrec_NForm.comp .fst)
    (primrec₂_condFormula_and.comp (primrec_NForm.comp .snd)
      (primrec₂_condFormula_cond.comp
        (primrec₂_condFormula_or.comp (primrec_FAtom.comp .fst) (primrec_FAtom.comp .snd))
        (primrec₂_condFormula_and.comp (primrec_FAtom.comp .fst)
          (primrec_FAtom.comp .snd))))).of_eq
    fun p ↦ (equivForm_def p.1 p.2).symm).to₂

private lemma primrec_ZForm : Primrec ZForm :=
  (primrec₂_condFormula_and.comp primrec_NForm (primrec_condFormula_neg.comp
    (primrec₂_condFormula_ex.comp Primrec.succ (primrec₂_ltForm.comp Primrec.succ .id)))).of_eq
    fun x ↦ (ZForm_def x).symm

private lemma primrec₂_SForm : Primrec₂ SForm := by
  have pz : Primrec fun p : ℕ × ℕ ↦ max p.1 p.2 + 1 := Primrec.succ.comp Primrec.nat_max
  exact ((primrec₂_condFormula_and.comp primrec₂_ltForm
    (primrec_condFormula_neg.comp (primrec₂_condFormula_ex.comp pz
      (primrec₂_condFormula_and.comp (primrec₂_ltForm.comp .fst pz)
        (primrec₂_ltForm.comp pz .snd))))).of_eq fun p ↦ (SForm_def p.1 p.2).symm).to₂

private lemma primrec_binEx {α : Type*} [Primcodable α]
    {nv₁ nv₂ : α → ℕ} {pf₀ pf₁ ptail : α → CondFormula}
    (h1 : Primrec nv₁) (h2 : Primrec nv₂)
    (hc0 : Primrec pf₀) (hc1 : Primrec pf₁) (ht : Primrec ptail) :
    Primrec fun a ↦ binEx (nv₁ a) (nv₂ a) (pf₀ a) (pf₁ a) (ptail a) :=
  primrec₂_condFormula_ex.comp h1 (primrec₂_condFormula_and.comp (primrec_NForm.comp h1)
    (primrec₂_condFormula_ex.comp h2 (primrec₂_condFormula_and.comp (primrec_NForm.comp h2)
      (primrec₂_condFormula_and.comp hc0 (primrec₂_condFormula_and.comp hc1 ht)))))

private def termTransCode (tc outVar m : ℕ) : CondFormula :=
  let tag := tc.unpair.1; let pay := tc.unpair.2
  if tag = 0 then equivForm (2 * pay) outVar
  else if tag = 1 then ZForm outVar
  else if tag = 2 then
    let z := 2 * m + 1
    .ex z ((NForm z).and ((ZForm z).and (SForm z outVar)))
  else if h34 : tag = 3 ∨ tag = 4 then
    have hlt : pay < tc := FirstOrder.Arithmetic.nat_unpair_right_lt_of_pos_left (by omega)
    have h1 : pay.unpair.1 < tc := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
    have h2 : pay.unpair.2 < tc := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
    let v₁ := 2 * m + 1; let v₂ := 2 * (m + 1) + 1
    let f₀ := termTransCode pay.unpair.1 v₁ (m + 2)
    let f₁ := termTransCode pay.unpair.2 v₂ (m + 2)
    binEx v₁ v₂ f₀ f₁ (if tag = 3 then AAtom v₁ v₂ outVar else MAtom v₁ v₂ outVar)
  else CondFormula.bot
termination_by tc

private lemma primrec_termTransCode :
    Primrec fun q : ℕ × ℕ × ℕ ↦ termTransCode q.1 q.2.1 q.2.2 := by
  let f : PUnit.{1} → ℕ × ℕ × ℕ → CondFormula := fun _ q ↦ termTransCode q.1 q.2.1 q.2.2
  let sub : PUnit.{1} → ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) := fun _ q ↦
    if q.1.unpair.1 = 3 ∨ q.1.unpair.1 = 4 then
      [(q.1.unpair.2.unpair.1, 2 * q.2.2 + 1, q.2.2 + 2),
       (q.1.unpair.2.unpair.2, 2 * (q.2.2 + 1) + 1, q.2.2 + 2)]
    else []
  let step : PUnit.{1} → (ℕ × ℕ × ℕ) × List CondFormula → Option CondFormula := fun _ p ↦
    let q := p.1; let rs := p.2
    let tag := q.1.unpair.1; let pay := q.1.unpair.2
    let v₁ := 2 * q.2.2 + 1; let v₂ := 2 * (q.2.2 + 1) + 1
    some <|
      if tag = 0 then equivForm (2 * pay) q.2.1
      else if tag = 1 then ZForm q.2.1
      else if tag = 2 then .ex v₁ ((NForm v₁).and ((ZForm v₁).and (SForm v₁ q.2.1)))
      else if tag = 3 then
        binEx v₁ v₂ (rs.getD 0 CondFormula.bot) (rs.getD 1 CondFormula.bot) (AAtom v₁ v₂ q.2.1)
      else if tag = 4 then
        binEx v₁ v₂ (rs.getD 0 CondFormula.bot) (rs.getD 1 CondFormula.bot) (MAtom v₁ v₂ q.2.1)
      else CondFormula.bot
  have pq : Primrec fun x : PUnit.{1} × (ℕ × ℕ × ℕ) ↦ x.2 := .snd
  have ptc := Primrec.fst.comp pq
  have pout := Primrec.fst.comp (Primrec.snd.comp pq)
  have pm := Primrec.snd.comp (Primrec.snd.comp pq)
  have ptag := Primrec.fst.comp (Primrec.unpair.comp ptc)
  have ppay := Primrec.snd.comp (Primrec.unpair.comp ptc)
  have pv1 := Primrec.nat_double_succ.comp pm
  have pv2 := Primrec.nat_double_succ.comp (Primrec.succ.comp pm)
  have pm2 := Primrec.succ.comp (Primrec.succ.comp pm)
  have hsub : Primrec₂ sub := (Primrec.ite
    (PrimrecPred.or (Primrec.eq.comp ptag (.const 3)) (Primrec.eq.comp ptag (.const 4)))
    (Primrec.list_cons.comp
      ((Primrec.fst.comp (Primrec.unpair.comp ppay)).pair (pv1.pair pm2))
      (Primrec.list_cons.comp
        ((Primrec.snd.comp (Primrec.unpair.comp ppay)).pair (pv2.pair pm2))
        (.const []))) (.const [])).to₂
  have p1 : Primrec fun x : PUnit.{1} × (ℕ × ℕ × ℕ) × List CondFormula ↦ x.2.1 :=
    Primrec.fst.comp .snd
  have prs :=
    Primrec.snd.comp (Primrec.snd (α := PUnit.{1}) (β := (ℕ × ℕ × ℕ) × List CondFormula))
  have stc := Primrec.fst.comp p1
  have sout := Primrec.fst.comp (Primrec.snd.comp p1)
  have sm := Primrec.snd.comp (Primrec.snd.comp p1)
  have stag := Primrec.fst.comp (Primrec.unpair.comp stc)
  have spay := Primrec.snd.comp (Primrec.unpair.comp stc)
  have sv1 := Primrec.nat_double_succ.comp sm
  have sv2 := Primrec.nat_double_succ.comp (Primrec.succ.comp sm)
  have r0 := (Primrec.list_getD CondFormula.bot).comp prs (.const 0)
  have r1 := (Primrec.list_getD CondFormula.bot).comp prs (.const 1)
  have hb2 := primrec₂_condFormula_ex.comp sv1 (primrec₂_condFormula_and.comp
    (primrec_NForm.comp sv1) (primrec₂_condFormula_and.comp (primrec_ZForm.comp sv1)
      (primrec₂_SForm.comp sv1 sout)))
  have hbin (a : ℕ → ℕ → ℕ → CondFormula) (ha : Primrec fun q : ℕ × ℕ × ℕ ↦ a q.1 q.2.1 q.2.2) :=
    primrec_binEx sv1 sv2 r0 r1 (ha.comp (sv1.pair (sv2.pair sout)))
  have hstep : Primrec₂ step := (Primrec.option_some.comp <|
    Primrec.ite (Primrec.eq.comp stag (.const 0))
      (primrec₂_equivForm.comp (Primrec.nat_double.comp spay) sout) <|
    Primrec.ite (Primrec.eq.comp stag (.const 1)) (primrec_ZForm.comp sout) <|
    Primrec.ite (Primrec.eq.comp stag (.const 2)) hb2 <|
    Primrec.ite (Primrec.eq.comp stag (.const 3))
      (hbin AAtom (primrec_ternAtom 0 AAtom AAtom_def)) <|
    Primrec.ite (Primrec.eq.comp stag (.const 4))
      (hbin MAtom (primrec_ternAtom 1 MAtom MAtom_def)) (.const CondFormula.bot)).to₂
  have hord : ∀ a q q', q' ∈ sub a q → q'.1 < q.1 := by
    intro _ q q' hmem; dsimp only [sub] at hmem; split_ifs at hmem with h34
    · have hp := FirstOrder.Arithmetic.nat_unpair_right_lt_of_pos_left (n := q.1) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact lt_of_le_of_lt (Nat.unpair_left_le _) hp
      · exact lt_of_le_of_lt (Nat.unpair_right_le _) hp
    · cases hmem
  have hf := Primrec.nat_omega_rec f (Primrec.fst.comp .snd).to₂ hsub hstep hord fun _ q ↦ by
    dsimp only [f, step, sub]; apply congrArg some
    rw [termTransCode]
    by_cases h0 : q.1.unpair.1 = 0; · simp [h0]
    · by_cases h1 : q.1.unpair.1 = 1; · simp [h1]
      · by_cases h2 : q.1.unpair.1 = 2; · simp [h2]
        · by_cases h3 : q.1.unpair.1 = 3; · simp [h3]
          · by_cases h4 : q.1.unpair.1 = 4
            · simp [h4]
            · simp [h0, h1, h2, h3, h4]
  exact hf.comp (.const PUnit.unit) .id

private lemma termTransCode_encodeTerm {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    ∀ outVar m : ℕ, termTransCode (FirstOrder.Arithmetic.encodeTerm t) outVar m =
      termEvalForm 0 Empty.elim t outVar m := by
  induction t with
  | var s =>
    intro outVar m; rcases s with e | i; · exact e.elim
    rw [FirstOrder.Arithmetic.encodeTerm_var, termTransCode]; simp [termEvalForm]
  | func f ts ih =>
    intro outVar m; rcases f with f | f; · cases f with
      | zero =>
        have henc : FirstOrder.Arithmetic.encodeTerm
            (Term.func (Sum.inl semiringFunc.zero) ts) = Nat.pair 1 0 :=
          (congrArg FirstOrder.Arithmetic.encodeTerm
            (congrArg (Term.func _) (Subsingleton.elim _ _) :
              Term.func (Sum.inl semiringFunc.zero) ts =
                (0 : Language.arithmetic.Term (Empty ⊕ Fin k)))).trans
            FirstOrder.Arithmetic.encodeTerm_zero
        rw [termTransCode]; simp only [henc, Nat.unpair_pair, ↓reduceIte,
          show (1 : ℕ) = 0 ↔ False by decide]; simp [termEvalForm]
      | one =>
        have henc : FirstOrder.Arithmetic.encodeTerm
            (Term.func (Sum.inl semiringFunc.one) ts) = Nat.pair 2 0 :=
          (congrArg FirstOrder.Arithmetic.encodeTerm
            (congrArg (Term.func _) (Subsingleton.elim _ _) :
              Term.func (Sum.inl semiringFunc.one) ts =
                (1 : Language.arithmetic.Term (Empty ⊕ Fin k)))).trans
            FirstOrder.Arithmetic.encodeTerm_one
        rw [termTransCode]; simp only [henc, Nat.unpair_pair, ↓reduceIte,
          show (2 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 1 ↔ False by decide]
        simp [termEvalForm]
      | add =>
        have h' : FirstOrder.Arithmetic.encodeTerm (Term.func (Sum.inl semiringFunc.add) ts) =
            Nat.pair 3 (Nat.pair (FirstOrder.Arithmetic.encodeTerm (ts 0))
              (FirstOrder.Arithmetic.encodeTerm (ts 1))) :=
          FirstOrder.Arithmetic.encodeTerm_add (ts 0) (ts 1)
        rw [termTransCode]
        simp only [h', Nat.unpair_pair, ↓reduceIte, ↓reduceDIte,
          show (3 : ℕ) = 0 ↔ False by decide, show (3 : ℕ) = 1 ↔ False by decide,
          show (3 : ℕ) = 2 ↔ False by decide, true_or, ih 0, ih 1]
        simp [termEvalForm]
      | mul =>
        have h' : FirstOrder.Arithmetic.encodeTerm (Term.func (Sum.inl semiringFunc.mul) ts) =
            Nat.pair 4 (Nat.pair (FirstOrder.Arithmetic.encodeTerm (ts 0))
              (FirstOrder.Arithmetic.encodeTerm (ts 1))) :=
          FirstOrder.Arithmetic.encodeTerm_mul (ts 0) (ts 1)
        rw [termTransCode]
        simp only [h', Nat.unpair_pair, ↓reduceIte, ↓reduceDIte,
          show (4 : ℕ) = 0 ↔ False by decide, show (4 : ℕ) = 1 ↔ False by decide,
          show (4 : ℕ) = 2 ↔ False by decide, show (4 : ℕ) = 3 ↔ False by decide, or_true,
          ih 0, ih 1]
        simp [termEvalForm]
    · exact f.elim

private def formulaTransCode (fc k : ℕ) : CondFormula :=
  let tag := fc.unpair.1; let pay := fc.unpair.2
  if tag = 0 then CondFormula.bot
  else if tag = 1 then
    binEx 1 3 (termTransCode pay.unpair.1 1 2) (termTransCode pay.unpair.2 3 2) (equivForm 1 3)
  else if tag = 2 then
    binEx 1 3 (termTransCode pay.unpair.1 1 2) (termTransCode pay.unpair.2 3 2)
      ((ltForm 1 3).or (equivForm 1 3))
  else if h3 : tag = 3 then
    have hlt : pay < fc := FirstOrder.Arithmetic.nat_unpair_right_lt_of_pos_left (by omega)
    have h1 : pay.unpair.1 < fc := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
    have h2 : pay.unpair.2 < fc := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
    .imp (formulaTransCode pay.unpair.1 k) (formulaTransCode pay.unpair.2 k)
  else if h4 : tag = 4 then
    have hp : pay < fc := FirstOrder.Arithmetic.nat_unpair_right_lt_of_pos_left (by omega)
    .all (2 * k) ((NForm (2 * k)).imp (formulaTransCode pay (k + 1)))
  else CondFormula.bot
termination_by fc

private lemma primrec₂_formulaTransCode : Primrec₂ formulaTransCode := by
  let f : PUnit.{1} → ℕ × ℕ → CondFormula := fun _ q ↦ formulaTransCode q.1 q.2
  let sub : PUnit.{1} → ℕ × ℕ → List (ℕ × ℕ) := fun _ q ↦
    if q.1.unpair.1 = 3 then [(q.1.unpair.2.unpair.1, q.2), (q.1.unpair.2.unpair.2, q.2)]
    else if q.1.unpair.1 = 4 then [(q.1.unpair.2, q.2 + 1)]
    else []
  let step : PUnit.{1} → (ℕ × ℕ) × List CondFormula → Option CondFormula := fun _ p ↦
    let tag := p.1.1.unpair.1; let pay := p.1.1.unpair.2; let k := p.1.2; let rs := p.2
    some <|
      if tag = 0 then CondFormula.bot
      else if tag = 1 then
        binEx 1 3 (termTransCode pay.unpair.1 1 2) (termTransCode pay.unpair.2 3 2)
          (equivForm 1 3)
      else if tag = 2 then
        binEx 1 3 (termTransCode pay.unpair.1 1 2) (termTransCode pay.unpair.2 3 2)
          ((ltForm 1 3).or (equivForm 1 3))
      else if tag = 3 then .imp (rs.getD 0 CondFormula.bot) (rs.getD 1 CondFormula.bot)
      else if tag = 4 then .all (2 * k) ((NForm (2 * k)).imp (rs.getD 0 CondFormula.bot))
      else CondFormula.bot
  have pq : Primrec fun x : PUnit.{1} × ℕ × ℕ ↦ x.2 := .snd
  have ptag := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp pq))
  have ppay := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp pq))
  have pk := Primrec.snd.comp pq
  have hsub : Primrec₂ sub := (Primrec.ite (Primrec.eq.comp ptag (.const 3))
    (Primrec.list_cons.comp ((Primrec.fst.comp (Primrec.unpair.comp ppay)).pair pk)
      (Primrec.list_cons.comp ((Primrec.snd.comp (Primrec.unpair.comp ppay)).pair pk)
        (.const [])))
    (Primrec.ite (Primrec.eq.comp ptag (.const 4))
      (Primrec.list_cons.comp (ppay.pair (Primrec.succ.comp pk)) (.const []))
      (.const []))).to₂
  have p1 : Primrec fun x : PUnit.{1} × (ℕ × ℕ) × List CondFormula ↦ x.2.1 :=
    Primrec.fst.comp .snd
  have prs :=
    Primrec.snd.comp (Primrec.snd (α := PUnit.{1}) (β := (ℕ × ℕ) × List CondFormula))
  have stag := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp p1))
  have spay := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp p1))
  have sk := Primrec.snd.comp p1
  have st1 := primrec_termTransCode.comp
    ((Primrec.fst.comp (Primrec.unpair.comp spay)).pair (.const (1, 2)))
  have st2 := primrec_termTransCode.comp
    ((Primrec.snd.comp (Primrec.unpair.comp spay)).pair (.const (3, 2)))
  have r0 := (Primrec.list_getD CondFormula.bot).comp prs (.const 0)
  have r1 := (Primrec.list_getD CondFormula.bot).comp prs (.const 1)
  have sz := Primrec.nat_double.comp sk
  have hstep : Primrec₂ step := (Primrec.option_some.comp <|
    Primrec.ite (Primrec.eq.comp stag (.const 0)) (.const CondFormula.bot) <|
    Primrec.ite (Primrec.eq.comp stag (.const 1))
      (primrec_binEx (.const 1) (.const 3) st1 st2 (.const (equivForm 1 3))) <|
    Primrec.ite (Primrec.eq.comp stag (.const 2))
      (primrec_binEx (.const 1) (.const 3) st1 st2
        (.const ((ltForm 1 3).or (equivForm 1 3)))) <|
    Primrec.ite (Primrec.eq.comp stag (.const 3)) (primrec₂_condFormula_imp.comp r0 r1) <|
    Primrec.ite (Primrec.eq.comp stag (.const 4))
      (primrec₂_condFormula_all.comp sz
        (primrec₂_condFormula_imp.comp (primrec_NForm.comp sz) r0))
      (.const CondFormula.bot)).to₂
  have hord : ∀ a q q', q' ∈ sub a q → q'.1 < q.1 := by
    intro _ q q' hmem; dsimp only [sub] at hmem; split_ifs at hmem with h3 h4
    · have hp := FirstOrder.Arithmetic.nat_unpair_right_lt_of_pos_left (n := q.1) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact lt_of_le_of_lt (Nat.unpair_left_le _) hp
      · exact lt_of_le_of_lt (Nat.unpair_right_le _) hp
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact FirstOrder.Arithmetic.nat_unpair_right_lt_of_pos_left (n := q.1) (by omega)
    · cases hmem
  have hf := Primrec.nat_omega_rec f (Primrec.fst.comp .snd).to₂ hsub hstep hord fun _ q ↦ by
    dsimp only [f, step, sub]; apply congrArg some
    rw [formulaTransCode]
    by_cases h0 : q.1.unpair.1 = 0; · simp [h0]
    · by_cases h1 : q.1.unpair.1 = 1; · simp [h1]
      · by_cases h2 : q.1.unpair.1 = 2; · simp [h2]
        · by_cases h3 : q.1.unpair.1 = 3; · simp [h3]
          · by_cases h4 : q.1.unpair.1 = 4
            · simp [h4]
            · simp [h0, h1, h2, h3, h4]
  exact (hf.comp (.const PUnit.unit) .id).to₂

private lemma formulaTransCode_encodeBoundedFormula :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      formulaTransCode (FirstOrder.Arithmetic.encodeBoundedFormula φ) k =
        boundedFormulaTrans 0 Empty.elim φ
  | k, .falsum => by
    have henc : FirstOrder.Arithmetic.encodeBoundedFormula
        (.falsum : Language.arithmetic.BoundedFormula Empty k) = Nat.pair 0 0 :=
      FirstOrder.Arithmetic.encodeBoundedFormula_bot
    rw [formulaTransCode]; simp [henc, Nat.unpair_pair, boundedFormulaTrans]
  | k, .equal t₁ t₂ => by
    have henc : FirstOrder.Arithmetic.encodeBoundedFormula (BoundedFormula.equal t₁ t₂) =
        Nat.pair 1 (Nat.pair (FirstOrder.Arithmetic.encodeTerm t₁)
          (FirstOrder.Arithmetic.encodeTerm t₂)) :=
      FirstOrder.Arithmetic.encodeBoundedFormula_equal t₁ t₂
    rw [formulaTransCode]; simp [henc, termTransCode_encodeTerm t₁, termTransCode_encodeTerm t₂,
      boundedFormulaTrans]
  | k, .rel (.inl r) _ => r.elim
  | k, .rel (.inr r) ts => by
    cases r
    have hle : BoundedFormula.rel (Sum.inr Language.orderRel.le) ts = (ts 0).le (ts 1) :=
      congrArg (BoundedFormula.rel _) (funext fun i ↦ by fin_cases i <;> rfl)
    have henc : FirstOrder.Arithmetic.encodeBoundedFormula
        (BoundedFormula.rel (Sum.inr Language.orderRel.le) ts) =
        Nat.pair 2 (Nat.pair (FirstOrder.Arithmetic.encodeTerm (ts 0))
          (FirstOrder.Arithmetic.encodeTerm (ts 1))) :=
      (congrArg FirstOrder.Arithmetic.encodeBoundedFormula hle).trans
        (FirstOrder.Arithmetic.encodeBoundedFormula_le (ts 0) (ts 1))
    rw [formulaTransCode]
    simp [henc, termTransCode_encodeTerm (ts 0), termTransCode_encodeTerm (ts 1),
      boundedFormulaTrans]
  | k, .imp φ₁ φ₂ => by
    rw [formulaTransCode, FirstOrder.Arithmetic.encodeBoundedFormula_imp]
    simp only [Nat.unpair_pair, ↓reduceIte, ↓reduceDIte, show (3 : ℕ) = 0 ↔ False by decide,
      show (3 : ℕ) = 1 ↔ False by decide, show (3 : ℕ) = 2 ↔ False by decide]
    rw [formulaTransCode_encodeBoundedFormula φ₁, formulaTransCode_encodeBoundedFormula φ₂]; rfl
  | k, .all ψ => by
    rw [formulaTransCode, FirstOrder.Arithmetic.encodeBoundedFormula_all]
    simp only [Nat.unpair_pair, ↓reduceIte, ↓reduceDIte, show (4 : ℕ) = 0 ↔ False by decide,
      show (4 : ℕ) = 1 ↔ False by decide, show (4 : ℕ) = 2 ↔ False by decide,
      show (4 : ℕ) = 3 ↔ False by decide, formulaTransCode_encodeBoundedFormula ψ]
    simp [boundedFormulaTrans]

/-- Primitive-recursive Gödel-code reduction mapping an arithmetic sentence code
`FirstOrder.Arithmetic.encodeSentence α` to the conditional-logic formula code
`encodeCondFormula (.imp axConj (arithSentenceTrans α))`. -/
def arithCodeToCondCode (c : ℕ) : ℕ :=
  condImpCode (encodeCondFormula axConj) (encodeCondFormula (formulaTransCode c 0))

/-- `arithCodeToCondCode` is primitive recursive. -/
theorem primrec_arithCodeToCondCode : Primrec arithCodeToCondCode :=
  (primrec₂_condImpCode.comp (.const (encodeCondFormula axConj))
    (Primrec.encode.comp (primrec₂_formulaTransCode.comp .id (.const 0)))).of_eq fun c ↦ by
      rw [encode_condFormula_eq, arithCodeToCondCode]; rfl

/-- On every arithmetic sentence `α`, `arithCodeToCondCode` maps
`FirstOrder.Arithmetic.encodeSentence α` to
`encodeCondFormula (.imp axConj (arithSentenceTrans α))`. -/
@[simp] theorem arithCodeToCondCode_encodeSentence (α : Language.arithmetic.Sentence) :
    arithCodeToCondCode (FirstOrder.Arithmetic.encodeSentence α) =
      encodeCondFormula (.imp axConj (arithSentenceTrans α)) := by
  rw [arithCodeToCondCode, FirstOrder.Arithmetic.encodeSentence_def, arithSentenceTrans_def,
    formulaTransCode_encodeBoundedFormula, condImpCode_encodeCondFormula]

end Papers.arxiv_2608_07387
