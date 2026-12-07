module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, "From Phase
   Semantics to Base-extension Semantics (and back)", arXiv:2606.13855 (v2),
   https://arxiv.org/abs/2606.13855v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.Group.Multiset
public import Papers.arxiv_2606_13855.BaseExtension

/-!
# Classical Linear Logic Natural Deduction and Base-Extension Soundness

This module formalizes the natural deduction proof system for Classical Linear Logic (`LLProvable`)
and the base-extension soundness theorem from Appendix A of Ekaterina Piotrovskaya,
*From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v2`):

- The inductive natural deduction derivability relation `LLProvable Γ φ` (`Γ ⊢_{LL} φ`) covering
  all multiplicative-additive linear logic (MALL) rules, the six exponential rules (`!I`, `!E`,
  `Wk`, `Ctr`, `?I`, `?E`), and classical exponential De Morgan duality `(?φ)^\bot ⊢ !(φ^\bot)`,
  together with derived duality and structural-formula rules (`isStructFormula`, `wk_struct`,
  `ctr_struct`, `bangIntro_struct`, `questElim_struct`).
- Full semantic admissibility of every MALL and exponential rule for base-extension inference
  support `Base.ContextSupports`, including multiset exponential promotion
  (`ContextSupports.bangIntro_multiset`), weakening (`ContextSupports.wk_bang_one`,
  `ContextSupports.wk_bang_multiset`), contraction (`ContextSupports.ctr_bang_multiset`), and
  semantic exponential duality (`Base.intersupported_perp_quest_bang_perp`,
  `ContextSupports.contextSupports_quest_of_bang_perp_bot`).
- Soundness in every atomic base (`soundness_in_base`) and universal base-extension soundness
  (`soundness`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_13855.LLProvable`
- `Papers.arxiv_2606_13855.LLProvable.bangPerpToPerpQuest`,
  `Papers.arxiv_2606_13855.LLProvable.quest_perp_bang_perp`,
  `Papers.arxiv_2606_13855.LLProvable.isStructFormula`,
  `Papers.arxiv_2606_13855.LLProvable.wk_struct`,
  `Papers.arxiv_2606_13855.LLProvable.ctr_struct`,
  `Papers.arxiv_2606_13855.LLProvable.bangIntro_struct`,
  `Papers.arxiv_2606_13855.LLProvable.questElim_struct`
- `Papers.arxiv_2606_13855.Base.ContextSupports.cut`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.raa`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.bangIntro`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.bangIntro_multiset`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.bangElim`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.wk_bang`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.wk_bang_one`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.wk_bang_multiset`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.ctr_bang`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.ctr_bang_multiset`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.questIntro`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.questElim`,
  `Papers.arxiv_2606_13855.Base.intersupported_perp_quest_bang_perp`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.contextSupports_quest_of_bang_perp_bot`
- `Papers.arxiv_2606_13855.soundness_in_base`,
  `Papers.arxiv_2606_13855.soundness`

## Source correspondence

- `arxiv_main.tex`:
  - Appendix A (lines 994–1028): `LLProvable`, `Base.ContextSupports.*`,
    `soundness_in_base`, `soundness`
  - Simulation base structural formulas (lines 1031–1095): `LLProvable.perpQuestToBangPerp`,
    `LLProvable.isStructFormula`, `LLProvable.wk_struct`, `LLProvable.ctr_struct`,
    `LLProvable.bangIntro_struct`, `LLProvable.questElim_struct`

## Formalization Notes

1. Soundness relies on the structural-preserving base extension relation
   `Base.IsExtension` formalized in `BaseExtension.lean`; under the literal definition of base
   extensions in `arXiv:2606.13855v2` (lines 347–349), exponential soundness fails (see
   `README.md#formalization-notes`).
2. Because linear negation `(-)^\bot` is formalized as a primitive connective of `Formula`
   (matching `arxiv_main.tex`, lines 152–161) rather than a syntactic De Morgan involution,
   `LLProvable` includes `perpQuestToBangPerp : {(?φ)^\bot} ⊢ !(φ^\bot)` so that the structural
   rules on `(?β)^\bot` in the simulation base (Definition A.11, line 1031) translate into
   `LLProvable` and completeness holds (`ErrataCounterexamples.lean` shows this rule is
   independent of the remaining constructors).
-/

public section

namespace Papers.arxiv_2606_13855

universe u v

/-! ### Classical Linear Logic Natural Deduction Proof System -/

/-- Natural deduction derivability `Γ ⊢_{LL} φ` in Classical Linear Logic over atomic carrier
`At`, combining the multiplicative-additive rules, the six exponential rules, and classical
exponential De Morgan duality `(?φ)^\bot ⊢ !(φ^\bot)`. -/
inductive LLProvable {At : Type u} : Multiset (Formula At) → Formula At → Prop
  /-- Identity axiom: `φ ⊢ φ`. -/
  | ax (φ : Formula At) : LLProvable {φ} φ
  /-- Cut rule: from `Γ ⊢ φ` and `φ, Δ ⊢ ψ`, derive `Γ, Δ ⊢ ψ`. -/
  | cut {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ φ → LLProvable (φ ::ₘ Δ) ψ → LLProvable (Γ + Δ) ψ
  /-- Reductio ad absurdum: from `φ^\bot, Γ ⊢ ⊥`, derive `Γ ⊢ φ`. -/
  | raa {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvable (φ.perp ::ₘ Γ) .bot → LLProvable Γ φ
  /-- Linear negation introduction: from `φ, Γ ⊢ ⊥`, derive `Γ ⊢ φ^\bot`. -/
  | perpIntro {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvable (φ ::ₘ Γ) .bot → LLProvable Γ φ.perp
  /-- Linear negation elimination: from `Γ ⊢ φ` and `Δ ⊢ φ^\bot`, derive `Γ, Δ ⊢ ⊥`. -/
  | perpElim {Γ Δ : Multiset (Formula At)} {φ : Formula At} :
      LLProvable Γ φ → LLProvable Δ φ.perp → LLProvable (Γ + Δ) .bot
  /-- Tensor introduction: from `Γ ⊢ φ` and `Δ ⊢ ψ`, derive `Γ, Δ ⊢ φ ⊗ ψ`. -/
  | tensorIntro {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ φ → LLProvable Δ ψ → LLProvable (Γ + Δ) (φ.tensor ψ)
  /-- Tensor elimination: from `Γ ⊢ φ ⊗ ψ` and `φ, ψ, Δ ⊢ χ`, derive `Γ, Δ ⊢ χ`. -/
  | tensorElim {Γ Δ : Multiset (Formula At)} {φ ψ χ : Formula At} :
      LLProvable Γ (φ.tensor ψ) → LLProvable (φ ::ₘ ψ ::ₘ Δ) χ → LLProvable (Γ + Δ) χ
  /-- Multiplicative unit introduction: `⊢ 1`. -/
  | oneIntro : LLProvable 0 .one
  /-- Multiplicative unit elimination: from `Γ ⊢ 1` and `Δ ⊢ χ`, derive `Γ, Δ ⊢ χ`. -/
  | oneElim {Γ Δ : Multiset (Formula At)} {χ : Formula At} :
      LLProvable Γ .one → LLProvable Δ χ → LLProvable (Γ + Δ) χ
  /-- Par introduction: from `φ^\bot, ψ^\bot, Γ ⊢ ⊥`, derive `Γ ⊢ φ ⅋ ψ`. -/
  | parrIntro {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable (φ.perp ::ₘ ψ.perp ::ₘ Γ) .bot → LLProvable Γ (φ.parr ψ)
  /-- Par elimination: from `Γ ⊢ φ ⅋ ψ`, `φ, Δ ⊢ ⊥`, and `ψ, Θ ⊢ χ`, derive `Γ, Δ, Θ ⊢ χ`. -/
  | parrElim {Γ Δ Θ : Multiset (Formula At)} {φ ψ χ : Formula At} :
      LLProvable Γ (φ.parr ψ) → LLProvable (φ ::ₘ Δ) .bot →
      LLProvable (ψ ::ₘ Θ) χ → LLProvable (Γ + Δ + Θ) χ
  /-- Additive conjunction introduction: from `Γ ⊢ φ` and `Γ ⊢ ψ`, derive `Γ ⊢ φ & ψ`. -/
  | withIntro {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ φ → LLProvable Γ ψ → LLProvable Γ (φ.withOp ψ)
  /-- Left additive conjunction elimination: from `Γ ⊢ φ & ψ`, derive `Γ ⊢ φ`. -/
  | withElimLeft {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ (φ.withOp ψ) → LLProvable Γ φ
  /-- Right additive conjunction elimination: from `Γ ⊢ φ & ψ`, derive `Γ ⊢ ψ`. -/
  | withElimRight {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ (φ.withOp ψ) → LLProvable Γ ψ
  /-- Left additive disjunction introduction: from `Γ ⊢ φ`, derive `Γ ⊢ φ ⊕ ψ`. -/
  | oplusIntroLeft {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ φ → LLProvable Γ (φ.oplus ψ)
  /-- Right additive disjunction introduction: from `Γ ⊢ ψ`, derive `Γ ⊢ φ ⊕ ψ`. -/
  | oplusIntroRight {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ ψ → LLProvable Γ (φ.oplus ψ)
  /-- Additive disjunction elimination: from `Γ ⊢ φ ⊕ ψ`, `φ, Δ ⊢ χ`, and `ψ, Δ ⊢ χ`,
  derive `Γ, Δ ⊢ χ`. -/
  | oplusElim {Γ Δ : Multiset (Formula At)} {φ ψ χ : Formula At} :
      LLProvable Γ (φ.oplus ψ) → LLProvable (φ ::ₘ Δ) χ →
      LLProvable (ψ ::ₘ Δ) χ → LLProvable (Γ + Δ) χ
  /-- Additive truth introduction: `Γ ⊢ ⊤`. -/
  | topIntro (Γ : Multiset (Formula At)) : LLProvable Γ .top
  /-- Additive falsity elimination: from `Γ ⊢ 0`, derive `Γ, Δ ⊢ χ`. -/
  | zeroElim {Γ Δ : Multiset (Formula At)} {χ : Formula At} :
      LLProvable Γ .zero → LLProvable (Γ + Δ) χ
  /-- Exponential promotion (`!I`): from `Γ_i ⊢ !ψ_i` and `!ψ_1, ..., !ψ_n ⊢ φ`, derive
  `Γ_1, ..., Γ_n ⊢ !φ`. -/
  | bangIntro {Γs : List (Multiset (Formula At))} {ψs : List (Formula At)} {φ : Formula At}
      (hlen : Γs.length = ψs.length) :
      (∀ i : Fin ψs.length,
        LLProvable (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (ψs[i.1]'i.2).bang) →
      LLProvable (Multiset.ofList (ψs.map Formula.bang)) φ →
      LLProvable Γs.sum φ.bang
  /-- Exponential dereliction (`!E`): from `Γ ⊢ !φ`, derive `Γ ⊢ φ`. -/
  | bangElim {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvable Γ φ.bang → LLProvable Γ φ
  /-- Exponential weakening (`Wk`): from `Γ ⊢ !φ` and `Δ ⊢ ψ`, derive `Γ, Δ ⊢ ψ`. -/
  | wk {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ φ.bang → LLProvable Δ ψ → LLProvable (Γ + Δ) ψ
  /-- Exponential contraction (`Ctr`): from `Γ ⊢ !φ` and `!φ, !φ, Δ ⊢ ψ`, derive `Γ, Δ ⊢ ψ`. -/
  | ctr {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvable Γ φ.bang → LLProvable (φ.bang ::ₘ φ.bang ::ₘ Δ) ψ → LLProvable (Γ + Δ) ψ
  /-- Why-not introduction (`?I`): from `Γ ⊢ φ`, derive `Γ ⊢ ?φ`. -/
  | questIntro {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvable Γ φ → LLProvable Γ φ.quest
  /-- Why-not elimination (`?E`): from `Γ ⊢ ?φ`, `Δ_i ⊢ !ψ_i`, and `φ, !ψ_1, ..., !ψ_n ⊢ χ`
  with `χ = ⊥` or `χ = ?δ`, derive `Γ, Δ_1, ..., Δ_n ⊢ χ`. -/
  | questElim {Γ : Multiset (Formula At)} {Δs : List (Multiset (Formula At))}
      {ψs : List (Formula At)} {φ χ : Formula At}
      (hlen : Δs.length = ψs.length)
      (hχ : χ = .bot ∨ ∃ δ, χ = Formula.quest δ) :
      LLProvable Γ φ.quest →
      (∀ i : Fin ψs.length,
        LLProvable (Δs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (ψs[i.1]'i.2).bang) →
      LLProvable (φ ::ₘ Multiset.ofList (ψs.map Formula.bang)) χ →
      LLProvable (Γ + Δs.sum) χ
  /-- Classical exponential De Morgan duality: `(?φ)^\bot ⊢ !(φ^\bot)`. -/
  | perpQuestToBangPerp (φ : Formula At) : LLProvable {φ.quest.perp} φ.perp.bang

namespace LLProvable

variable {At : Type u}

/-- Single-premise cut: from `Γ ⊢ φ` and `φ ⊢ ψ`, derive `Γ ⊢ ψ`. -/
theorem cut_singleton {Γ : Multiset (Formula At)} {φ ψ : Formula At}
    (h1 : LLProvable Γ φ) (h2 : LLProvable {φ} ψ) : LLProvable Γ ψ := by
  have h := h1.cut (Δ := 0) (by simpa using h2)
  simpa using h

/-- Converse classical exponential De Morgan duality: `!(φ^\bot) ⊢ (?φ)^\bot`. -/
theorem bangPerpToPerpQuest (φ : Formula At) : LLProvable {φ.perp.bang} φ.quest.perp := by
  apply perpIntro
  have hbody : LLProvable (φ ::ₘ Multiset.ofList ([φ.perp].map Formula.bang)) .bot := by
    have h1 : LLProvable {φ} φ := .ax φ
    have h2 : LLProvable {φ.perp.bang} φ.perp := .bangElim (.ax φ.perp.bang)
    have h3 : LLProvable ({φ} + {φ.perp.bang}) .bot := .perpElim h1 h2
    simpa [Multiset.singleton_add] using h3
  have hq :
      LLProvable ({φ.quest} + ([{φ.perp.bang}] : List (Multiset (Formula At))).sum) .bot := by
    refine .questElim (Δs := [{φ.perp.bang}]) (ψs := [φ.perp]) rfl (Or.inl rfl)
      (.ax φ.quest) ?_ hbody
    intro i
    have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    simpa [hi] using LLProvable.ax φ.perp.bang
  simpa [Multiset.singleton_add] using hq

/-- Derived duality `?φ ⊢ (!(φ^\bot))^\bot`. -/
theorem quest_perp_bang_perp (φ : Formula At) : LLProvable {φ.quest} φ.perp.bang.perp := by
  apply perpIntro
  have h := LLProvable.perpElim (.ax φ.quest) (bangPerpToPerpQuest φ)
  have heq : {φ.quest} + {φ.perp.bang} = φ.perp.bang ::ₘ {φ.quest} := by
    rw [add_comm, Multiset.singleton_add]
  rwa [heq] at h

/-- A formula is *structural* if it has the shape `!β` or `(?β)^\bot` for some formula `β`. -/
@[expose]
def isStructFormula (χ : Formula At) : Prop :=
  (∃ β, χ = Formula.bang β) ∨ (∃ β, χ = (Formula.quest β).perp)

/-- Definitional unfolding of `LLProvable.isStructFormula`. -/
theorem isStructFormula_iff (χ : Formula At) :
    isStructFormula χ ↔ (∃ β, χ = Formula.bang β) ∨ (∃ β, χ = (Formula.quest β).perp) := Iff.rfl

@[simp]
theorem isStructFormula_bang (β : Formula At) : isStructFormula β.bang :=
  Or.inl ⟨β, rfl⟩

@[simp]
theorem isStructFormula_perp_quest (β : Formula At) : isStructFormula β.quest.perp :=
  Or.inr ⟨β, rfl⟩

/-- Canonical inner formula associating `β` to `!β` and `β^\bot` to `(?β)^\bot`. -/
private def structInner : Formula At → Formula At
  | .bang β => β
  | .perp (.quest β) => β.perp
  | ψ => ψ

private theorem to_bang_of_isStructFormula {χ : Formula At} (hχ : isStructFormula χ) :
    LLProvable {χ} (structInner χ).bang := by
  rcases hχ with ⟨β, rfl⟩ | ⟨β, rfl⟩
  · exact .ax β.bang
  · exact .perpQuestToBangPerp β

private theorem from_bang_of_isStructFormula {χ : Formula At} (hχ : isStructFormula χ) :
    LLProvable {(structInner χ).bang} χ := by
  rcases hχ with ⟨β, rfl⟩ | ⟨β, rfl⟩
  · exact .ax β.bang
  · exact bangPerpToPerpQuest β

/-- Simultaneous unary cut along a list of pairwise provable formula translations. -/
private theorem cut_list_unary {αs βs : List (Formula At)} {Δ : Multiset (Formula At)}
    {φ : Formula At} (hlen : αs.length = βs.length)
    (hstep : ∀ i : Fin βs.length,
      LLProvable {αs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)} (βs[i.1]'i.2))
    (hbody : LLProvable (Multiset.ofList βs + Δ) φ) :
    LLProvable (Multiset.ofList αs + Δ) φ := by
  induction βs generalizing αs Δ with
  | nil =>
    cases αs with
    | nil => exact hbody
    | cons _ _ => cases hlen
  | cons β βs ih =>
    cases αs with
    | nil => cases hlen
    | cons α αs =>
      have hlen' : αs.length = βs.length := Nat.succ.inj hlen
      have h0 : LLProvable {α} β := hstep ⟨0, Nat.succ_pos _⟩
      have hbody' : LLProvable (β ::ₘ (Multiset.ofList βs + Δ)) φ := by
        simpa [← Multiset.cons_coe, Multiset.cons_add] using hbody
      have hcut : LLProvable (Multiset.ofList βs + (α ::ₘ Δ)) φ := by
        have h1 := h0.cut hbody'
        have heq : {α} + (Multiset.ofList βs + Δ) = Multiset.ofList βs + (α ::ₘ Δ) := by
          simp only [← Multiset.singleton_add]
          ac_rfl
        rwa [heq] at h1
      have htail :
          ∀ i : Fin βs.length,
            LLProvable {αs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen'.symm)} (βs[i.1]'i.2) :=
        fun i ↦ hstep ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      have hres := ih hlen' htail hcut
      have heq : Multiset.ofList αs + (α ::ₘ Δ) = Multiset.ofList (α :: αs) + Δ := by
        simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
        ac_rfl
      rwa [heq] at hres

/-- Derived weakening for structural formulas `χ ∈ {!β, (?β)^\bot}`. -/
theorem wk_struct {Γ Δ : Multiset (Formula At)} {χ ψ : Formula At}
    (hχ : isStructFormula χ) (h1 : LLProvable Γ χ) (h2 : LLProvable Δ ψ) :
    LLProvable (Γ + Δ) ψ :=
  (h1.cut_singleton (to_bang_of_isStructFormula hχ)).wk h2

/-- Derived contraction for structural formulas `χ ∈ {!β, (?β)^\bot}`. -/
theorem ctr_struct {Γ Δ : Multiset (Formula At)} {χ ψ : Formula At}
    (hχ : isStructFormula χ) (h1 : LLProvable Γ χ) (h2 : LLProvable (χ ::ₘ χ ::ₘ Δ) ψ) :
    LLProvable (Γ + Δ) ψ := by
  set β := structInner χ
  have h1' : LLProvable Γ β.bang := h1.cut_singleton (to_bang_of_isStructFormula hχ)
  have hfrom : LLProvable {β.bang} χ := from_bang_of_isStructFormula hχ
  have h2a : LLProvable (χ ::ₘ β.bang ::ₘ Δ) ψ := by
    have h := hfrom.cut h2
    have heq : {β.bang} + (χ ::ₘ Δ) = χ ::ₘ β.bang ::ₘ Δ := by
      simp only [← Multiset.singleton_add]
      ac_rfl
    rwa [heq] at h
  have h2b : LLProvable (β.bang ::ₘ β.bang ::ₘ Δ) ψ := by
    have h := hfrom.cut h2a
    simpa [Multiset.singleton_add] using h
  exact h1'.ctr h2b

/-- Derived promotion (`!I`) for contexts of structural formulas `χ_i ∈ {!β_i, (?β_i)^\bot}`. -/
theorem bangIntro_struct {Γs : List (Multiset (Formula At))} {χs : List (Formula At)}
    {φ : Formula At} (hlen : Γs.length = χs.length)
    (hstruct : ∀ χ ∈ χs, isStructFormula χ)
    (hprem : ∀ i : Fin χs.length,
      LLProvable (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (χs[i.1]'i.2))
    (hbody : LLProvable (Multiset.ofList χs) φ) :
    LLProvable Γs.sum φ.bang := by
  let ψs : List (Formula At) := χs.map structInner
  have hlenψ : Γs.length = ψs.length := by
    simpa [ψs] using hlen
  have hprem' :
      ∀ i : Fin ψs.length,
        LLProvable (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlenψ.symm)) (ψs[i.1]'i.2).bang := by
    intro i
    have hi : i.1 < χs.length := by simpa [ψs] using i.2
    have hmem : χs[i.1]'hi ∈ χs := List.getElem_mem hi
    have hstep := to_bang_of_isStructFormula (hstruct _ hmem)
    have hp := hprem ⟨i.1, hi⟩
    simpa [ψs] using hp.cut_singleton hstep
  have hbody' : LLProvable (Multiset.ofList (ψs.map Formula.bang)) φ := by
    have hlenb : (ψs.map Formula.bang).length = χs.length := by simp [ψs]
    have hres := cut_list_unary (αs := ψs.map Formula.bang) (βs := χs) (Δ := 0) hlenb
      (fun i ↦ by
        have hmem : χs[i.1]'i.2 ∈ χs := List.getElem_mem i.2
        simpa [ψs] using from_bang_of_isStructFormula (hstruct _ hmem))
      (by simpa using hbody)
    simpa using hres
  exact .bangIntro hlenψ hprem' hbody'

/-- Derived why-not elimination (`?E`) with side contexts of structural formulas
`χ_i ∈ {!β_i, (?β_i)^\bot}`. -/
theorem questElim_struct {Γ : Multiset (Formula At)} {Δs : List (Multiset (Formula At))}
    {χs : List (Formula At)} {φ δ : Formula At}
    (hlen : Δs.length = χs.length)
    (hstruct : ∀ χ ∈ χs, isStructFormula χ)
    (hδ : δ = .bot ∨ ∃ α, δ = Formula.quest α)
    (hq : LLProvable Γ φ.quest)
    (hprem : ∀ i : Fin χs.length,
      LLProvable (Δs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (χs[i.1]'i.2))
    (hbody : LLProvable (φ ::ₘ Multiset.ofList χs) δ) :
    LLProvable (Γ + Δs.sum) δ := by
  let ψs : List (Formula At) := χs.map structInner
  have hlenψ : Δs.length = ψs.length := by
    simpa [ψs] using hlen
  have hprem' :
      ∀ i : Fin ψs.length,
        LLProvable (Δs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlenψ.symm)) (ψs[i.1]'i.2).bang := by
    intro i
    have hi : i.1 < χs.length := by simpa [ψs] using i.2
    have hmem : χs[i.1]'hi ∈ χs := List.getElem_mem hi
    have hstep := to_bang_of_isStructFormula (hstruct _ hmem)
    have hp := hprem ⟨i.1, hi⟩
    simpa [ψs] using hp.cut_singleton hstep
  have hbody' : LLProvable (φ ::ₘ Multiset.ofList (ψs.map Formula.bang)) δ := by
    have hlenb : (ψs.map Formula.bang).length = χs.length := by simp [ψs]
    have hres := cut_list_unary (αs := ψs.map Formula.bang) (βs := χs) (Δ := {φ}) hlenb
      (fun i ↦ by
        have hmem : χs[i.1]'i.2 ∈ χs := List.getElem_mem i.2
        simpa [ψs] using from_bang_of_isStructFormula (hstruct _ hmem))
      (by
        have heq : Multiset.ofList χs + {φ} = φ ::ₘ Multiset.ofList χs := by
          rw [add_comm, Multiset.singleton_add]
        rwa [heq])
    have heq :
        Multiset.ofList (ψs.map Formula.bang) + {φ} =
          φ ::ₘ Multiset.ofList (ψs.map Formula.bang) := by
      rw [add_comm, Multiset.singleton_add]
    rwa [heq] at hres
  exact .questElim hlenψ hδ hq hprem' hbody'

end LLProvable

/-! ### Semantic Admissibility of MALL and Exponential Rules in a Base -/

namespace Base

variable {At : Type u} {Atom : Type v}

/-- Semantic cut admissibility: if `Γ ⊩_B^L φ` and `φ, Δ ⊩_B^M ψ`, then `Γ, Δ ⊩_B^{L, M} ψ`. -/
theorem ContextSupports.cut {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {φ ψ : Formula Atom}
    (h1 : B.ContextSupports Γ L φ) (h2 : B.ContextSupports (φ ::ₘ Δ) M ψ) :
    B.ContextSupports (Γ + Δ) (L + M) ψ := by
  rw [contextSupports_def] at h1 h2 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have hφ : C.Supports (L + K₁) φ := h1 C hBC K₁ hK₁
  have hψ : C.Supports (M + ((L + K₁) + K₂)) ψ := h2 C hBC ((L + K₁) + K₂) (.cons hφ hK₂)
  have heq : L + M + (K₁ + K₂) = M + ((L + K₁) + K₂) := by ac_rfl
  rwa [heq]

/-- Simultaneous semantic cut along a list of formulas. -/
theorem ContextSupports.cut_list {B : Base At Atom}
    {Γs : List (Multiset (Formula Atom))} {Ls : List (Multiset Atom)}
    {αs : List (Formula Atom)} {Δ : Multiset (Formula Atom)} {M : Multiset Atom}
    {φ : Formula Atom}
    (hΓ : Γs.length = αs.length) (hL : Ls.length = αs.length)
    (hprem : ∀ i : Fin αs.length,
      B.ContextSupports (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hΓ.symm))
        (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hL.symm)) (αs[i.1]'i.2))
    (hbody : B.ContextSupports (Multiset.ofList αs + Δ) M φ) :
    B.ContextSupports (Γs.sum + Δ) (Ls.sum + M) φ := by
  induction αs generalizing Γs Ls Δ M with
  | nil =>
    cases Γs with
    | cons _ _ => cases hΓ
    | nil =>
      cases Ls with
      | cons _ _ => cases hL
      | nil => simpa using hbody
  | cons α αs ih =>
    cases Γs with
    | nil => cases hΓ
    | cons Γ Γs =>
      cases Ls with
      | nil => cases hL
      | cons L Ls =>
        have hΓ' : Γs.length = αs.length := Nat.succ.inj hΓ
        have hL' : Ls.length = αs.length := Nat.succ.inj hL
        have h0 : B.ContextSupports Γ L α := hprem ⟨0, Nat.succ_pos _⟩
        have hbody' : B.ContextSupports (α ::ₘ (Multiset.ofList αs + Δ)) M φ := by
          simpa [← Multiset.cons_coe, Multiset.cons_add] using hbody
        have hcut : B.ContextSupports (Multiset.ofList αs + (Γ + Δ)) (L + M) φ := by
          have h1 := h0.cut hbody'
          have heq : Γ + (Multiset.ofList αs + Δ) = Multiset.ofList αs + (Γ + Δ) := by ac_rfl
          rwa [heq] at h1
        have htail :
            ∀ i : Fin αs.length,
              B.ContextSupports (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hΓ'.symm))
                (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hL'.symm)) (αs[i.1]'i.2) :=
          fun i ↦ hprem ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        have hres := ih hΓ' hL' htail hcut
        have hctx : Γs.sum + (Γ + Δ) = (Γ :: Γs).sum + Δ := by
          simp only [List.sum_cons]
          ac_rfl
        have hatom : Ls.sum + (L + M) = (L :: Ls).sum + M := by
          simp only [List.sum_cons]
          ac_rfl
        rwa [hctx, hatom] at hres

/-- Contextual semantic reductio ad absurdum: if `φ^\bot, Γ ⊩_B^L ⊥`, then `Γ ⊩_B^L φ`. -/
theorem ContextSupports.raa {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ : Formula Atom}
    (h : B.ContextSupports (φ.perp ::ₘ Γ) L .bot) :
    B.ContextSupports Γ L φ := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  apply C.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro D hCD M hM
  have hbot : D.Supports (L + (M + K)) .bot :=
    h D (hBC.trans hCD) (M + K) (.cons hM (hK.mono hCD))
  have heq : L + K + M = L + (M + K) := by ac_rfl
  rwa [heq]

/-- Semantic negation introduction: if `φ, Γ ⊩_B^L ⊥`, then `Γ ⊩_B^L φ^\bot`. -/
theorem ContextSupports.perpIntro {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ : Formula Atom}
    (h : B.ContextSupports (φ ::ₘ Γ) L .bot) :
    B.ContextSupports Γ L φ.perp := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  rw [supports_perp_iff, contextSupports_singleton_iff]
  intro D hCD M hM
  have hbot : D.Supports (L + (M + K)) .bot :=
    h D (hBC.trans hCD) (M + K) (.cons hM (hK.mono hCD))
  have heq : L + K + M = L + (M + K) := by ac_rfl
  rwa [heq]

private theorem ContextSupports.combine_add {B : Base At Atom}
    {Γ Δ : Multiset (Formula Atom)} {L M : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.ContextSupports Γ L φ) (h2 : B.ContextSupports Δ M ψ)
    (hstep : ∀ C : Base At Atom, B.IsExtension C → ∀ A₁ A₂ : Multiset Atom,
      C.Supports A₁ φ → C.Supports A₂ ψ → C.Supports (A₁ + A₂) χ) :
    B.ContextSupports (Γ + Δ) (L + M) χ := by
  rw [contextSupports_def] at h1 h2 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have hres := hstep C hBC (L + K₁) (M + K₂) (h1 C hBC K₁ hK₁) (h2 C hBC K₂ hK₂)
  have heq : L + M + (K₁ + K₂) = L + K₁ + (M + K₂) := by ac_rfl
  rwa [heq]

/-- Semantic negation elimination: if `Γ ⊩_B^L φ` and `Δ ⊩_B^M φ^\bot`, then
`Γ, Δ ⊩_B^{L, M} ⊥`. -/
theorem ContextSupports.perpElim {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {φ : Formula Atom}
    (h1 : B.ContextSupports Γ L φ) (h2 : B.ContextSupports Δ M φ.perp) :
    B.ContextSupports (Γ + Δ) (L + M) .bot := by
  refine ContextSupports.combine_add h1 h2 (fun C _ A₁ A₂ hφ hφp ↦ ?_)
  rw [supports_perp_iff, contextSupports_singleton_iff] at hφp
  have hbot : C.Supports (A₂ + A₁) .bot := hφp C C.isExtension_refl A₁ hφ
  rwa [add_comm]

/-- Semantic tensor introduction: if `Γ ⊩_B^L φ` and `Δ ⊩_B^M ψ`, then
`Γ, Δ ⊩_B^{L, M} φ ⊗ ψ`. -/
theorem ContextSupports.tensorIntro {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {φ ψ : Formula Atom}
    (h1 : B.ContextSupports Γ L φ) (h2 : B.ContextSupports Δ M ψ) :
    B.ContextSupports (Γ + Δ) (L + M) (φ.tensor ψ) := by
  refine ContextSupports.combine_add h1 h2 (fun C _ A₁ A₂ hφ hψ ↦ ?_)
  rw [supports_tensor_iff]
  intro D hCD N hN
  rw [contextSupports_pair_iff] at hN
  have hbot : D.Supports (N + A₁ + A₂) .bot :=
    hN D D.isExtension_refl A₁ A₂ (hφ.mono hCD) (hψ.mono hCD)
  have heq : A₁ + A₂ + N = N + A₁ + A₂ := by ac_rfl
  rwa [heq]

/-- Semantic tensor elimination: if `Γ ⊩_B^L φ ⊗ ψ` and `φ, ψ, Δ ⊩_B^M χ`, then
`Γ, Δ ⊩_B^{L, M} χ`. -/
theorem ContextSupports.tensorElim {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.ContextSupports Γ L (φ.tensor ψ))
    (h2 : B.ContextSupports (φ ::ₘ ψ ::ₘ Δ) M χ) :
    B.ContextSupports (Γ + Δ) (L + M) χ := by
  rw [contextSupports_def] at h1 h2 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have h1' : C.Supports (L + K₁) (φ.tensor ψ) := h1 C hBC K₁ hK₁
  have h2' : C.ContextSupports (φ ::ₘ {ψ}) (M + K₂) χ := by
    rw [contextSupports_pair_iff]
    intro D hCD N₁ N₂ hN₁ hN₂
    have hχ : D.Supports (M + (N₁ + (N₂ + K₂))) χ :=
      h2 D (hBC.trans hCD) (N₁ + (N₂ + K₂)) (.cons hN₁ (.cons hN₂ (hK₂.mono hCD)))
    have heq : M + K₂ + N₁ + N₂ = M + (N₁ + (N₂ + K₂)) := by ac_rfl
    rwa [heq]
  have hres := C.supports_of_supports_tensor h1' h2'
  have heq : L + M + (K₁ + K₂) = (L + K₁) + (M + K₂) := by ac_rfl
  rwa [heq]

/-- Semantic multiplicative unit introduction: `∅ ⊩_B^∅ 1`. -/
theorem ContextSupports.oneIntro (B : Base At Atom) : B.ContextSupports 0 0 .one := by
  rw [B.contextSupports_zero_iff, B.supports_one_iff]
  intro C _ K hK
  simpa using hK

/-- Semantic multiplicative unit elimination: if `Γ ⊩_B^L 1` and `Δ ⊩_B^M χ`, then
`Γ, Δ ⊩_B^{L, M} χ`. -/
theorem ContextSupports.oneElim {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {χ : Formula Atom}
    (h1 : B.ContextSupports Γ L .one) (h2 : B.ContextSupports Δ M χ) :
    B.ContextSupports (Γ + Δ) (L + M) χ := by
  rw [contextSupports_def] at h1 h2 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have hres := C.supports_of_supports_one (h1 C hBC K₁ hK₁) (h2 C hBC K₂ hK₂)
  have heq : L + M + (K₁ + K₂) = (L + K₁) + (M + K₂) := by ac_rfl
  rwa [heq]

/-- Semantic par introduction: if `φ^\bot, ψ^\bot, Γ ⊩_B^L ⊥`, then `Γ ⊩_B^L φ ⅋ ψ`. -/
theorem ContextSupports.parrIntro {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ ψ : Formula Atom}
    (h : B.ContextSupports (φ.perp ::ₘ ψ.perp ::ₘ Γ) L .bot) :
    B.ContextSupports Γ L (φ.parr ψ) := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  rw [supports_parr_iff]
  intro D hCD M N hM hN
  have hMp : D.Supports M φ.perp := (D.supports_perp_iff M φ).mpr hM
  have hNp : D.Supports N ψ.perp := (D.supports_perp_iff N ψ).mpr hN
  have hbot : D.Supports (L + (M + (N + K))) .bot :=
    h D (hBC.trans hCD) (M + (N + K)) (.cons hMp (.cons hNp (hK.mono hCD)))
  have heq : L + K + M + N = L + (M + (N + K)) := by ac_rfl
  rwa [heq]

/-- Semantic par elimination: if `Γ ⊩_B^L φ ⅋ ψ`, `φ, Δ ⊩_B^M ⊥`, and `ψ, Θ ⊩_B^N χ`, then
`Γ, Δ, Θ ⊩_B^{L, M, N} χ`. -/
theorem ContextSupports.parrElim {B : Base At Atom} {Γ Δ Θ : Multiset (Formula Atom)}
    {L M N : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.ContextSupports Γ L (φ.parr ψ))
    (h2 : B.ContextSupports (φ ::ₘ Δ) M .bot)
    (h3 : B.ContextSupports (ψ ::ₘ Θ) N χ) :
    B.ContextSupports (Γ + Δ + Θ) (L + M + N) χ := by
  rw [contextSupports_def] at h1 h2 h3 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁₂, K₃, rfl, hK₁₂, hK₃⟩
  rw [supportsMultiset_add_iff] at hK₁₂
  rcases hK₁₂ with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have h1' : C.Supports (L + K₁) (φ.parr ψ) := h1 C hBC K₁ hK₁
  have h2' : C.ContextSupports {φ} (M + K₂) .bot := by
    rw [contextSupports_singleton_iff]
    intro D hCD P hP
    have hbot : D.Supports (M + (P + K₂)) .bot :=
      h2 D (hBC.trans hCD) (P + K₂) (.cons hP (hK₂.mono hCD))
    have heq : M + K₂ + P = M + (P + K₂) := by ac_rfl
    rwa [heq]
  have h3' : C.ContextSupports {ψ} (N + K₃) χ := by
    rw [contextSupports_singleton_iff]
    intro D hCD P hP
    have hχ : D.Supports (N + (P + K₃)) χ :=
      h3 D (hBC.trans hCD) (P + K₃) (.cons hP (hK₃.mono hCD))
    have heq : N + K₃ + P = N + (P + K₃) := by ac_rfl
    rwa [heq]
  have hres := C.supports_of_supports_parr h1' h2' h3'
  have heq : L + M + N + (K₁ + K₂ + K₃) = (L + K₁) + (M + K₂) + (N + K₃) := by ac_rfl
  rwa [heq]

/-- Semantic additive conjunction introduction: if `Γ ⊩_B^L φ` and `Γ ⊩_B^L ψ`, then
`Γ ⊩_B^L φ & ψ`. -/
theorem ContextSupports.withIntro {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ ψ : Formula Atom}
    (h1 : B.ContextSupports Γ L φ) (h2 : B.ContextSupports Γ L ψ) :
    B.ContextSupports Γ L (φ.withOp ψ) := by
  rw [contextSupports_def] at h1 h2 ⊢
  intro C hBC K hK
  exact (C.supports_withOp_iff (L + K) φ ψ).mpr ⟨h1 C hBC K hK, h2 C hBC K hK⟩

/-- Semantic left additive conjunction elimination: if `Γ ⊩_B^L φ & ψ`, then `Γ ⊩_B^L φ`. -/
theorem ContextSupports.withElimLeft {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ ψ : Formula Atom}
    (h : B.ContextSupports Γ L (φ.withOp ψ)) :
    B.ContextSupports Γ L φ := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  exact ((C.supports_withOp_iff (L + K) φ ψ).mp (h C hBC K hK)).1

/-- Semantic right additive conjunction elimination: if `Γ ⊩_B^L φ & ψ`, then `Γ ⊩_B^L ψ`. -/
theorem ContextSupports.withElimRight {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ ψ : Formula Atom}
    (h : B.ContextSupports Γ L (φ.withOp ψ)) :
    B.ContextSupports Γ L ψ := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  exact ((C.supports_withOp_iff (L + K) φ ψ).mp (h C hBC K hK)).2

/-- Semantic left additive disjunction introduction: if `Γ ⊩_B^L φ`, then `Γ ⊩_B^L φ ⊕ ψ`. -/
theorem ContextSupports.oplusIntroLeft {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ ψ : Formula Atom}
    (h : B.ContextSupports Γ L φ) :
    B.ContextSupports Γ L (φ.oplus ψ) := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  have hφ : C.Supports (L + K) φ := h C hBC K hK
  rw [supports_oplus_iff]
  intro D hCD M hMφ _
  rw [contextSupports_singleton_iff] at hMφ
  have hbot : D.Supports (M + (L + K)) .bot :=
    hMφ D D.isExtension_refl (L + K) (hφ.mono hCD)
  rwa [add_comm]

/-- Semantic right additive disjunction introduction: if `Γ ⊩_B^L ψ`, then `Γ ⊩_B^L φ ⊕ ψ`. -/
theorem ContextSupports.oplusIntroRight {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ ψ : Formula Atom}
    (h : B.ContextSupports Γ L ψ) :
    B.ContextSupports Γ L (φ.oplus ψ) := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  have hψ : C.Supports (L + K) ψ := h C hBC K hK
  rw [supports_oplus_iff]
  intro D hCD M _ hMψ
  rw [contextSupports_singleton_iff] at hMψ
  have hbot : D.Supports (M + (L + K)) .bot :=
    hMψ D D.isExtension_refl (L + K) (hψ.mono hCD)
  rwa [add_comm]

/-- Semantic additive disjunction elimination: if `Γ ⊩_B^L φ ⊕ ψ`, `φ, Δ ⊩_B^M χ`, and
`ψ, Δ ⊩_B^M χ`, then `Γ, Δ ⊩_B^{L, M} χ`. -/
theorem ContextSupports.oplusElim {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.ContextSupports Γ L (φ.oplus ψ))
    (h2 : B.ContextSupports (φ ::ₘ Δ) M χ)
    (h3 : B.ContextSupports (ψ ::ₘ Δ) M χ) :
    B.ContextSupports (Γ + Δ) (L + M) χ := by
  rw [contextSupports_def] at h1 h2 h3 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have h1' : C.Supports (L + K₁) (φ.oplus ψ) := h1 C hBC K₁ hK₁
  have h2' : C.ContextSupports {φ} (M + K₂) χ := by
    rw [contextSupports_singleton_iff]
    intro D hCD P hP
    have hχ : D.Supports (M + (P + K₂)) χ :=
      h2 D (hBC.trans hCD) (P + K₂) (.cons hP (hK₂.mono hCD))
    have heq : M + K₂ + P = M + (P + K₂) := by ac_rfl
    rwa [heq]
  have h3' : C.ContextSupports {ψ} (M + K₂) χ := by
    rw [contextSupports_singleton_iff]
    intro D hCD P hP
    have hχ : D.Supports (M + (P + K₂)) χ :=
      h3 D (hBC.trans hCD) (P + K₂) (.cons hP (hK₂.mono hCD))
    have heq : M + K₂ + P = M + (P + K₂) := by ac_rfl
    rwa [heq]
  have hres := C.supports_of_supports_oplus h1' h2' h3'
  have heq : L + M + (K₁ + K₂) = (L + K₁) + (M + K₂) := by ac_rfl
  rwa [heq]

/-- Semantic additive truth introduction: `Γ ⊩_B^L ⊤`. -/
theorem ContextSupports.topIntro (B : Base At Atom) (Γ : Multiset (Formula Atom))
    (L : Multiset Atom) : B.ContextSupports Γ L .top := by
  rw [B.contextSupports_def]
  intro C _ K _
  exact C.supports_top (L + K)

/-- Semantic additive falsity elimination: if `Γ ⊩_B^L 0`, then `Γ, Δ ⊩_B^{L, M} χ`. -/
theorem ContextSupports.zeroElim {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {χ : Formula Atom}
    (h : B.ContextSupports Γ L .zero) :
    B.ContextSupports (Γ + Δ) (L + M) χ := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, _⟩
  have hres := C.supports_of_supports_zero (K := M + K₂) (χ := χ) (h C hBC K₁ hK₁)
  have heq : L + M + (K₁ + K₂) = (L + K₁) + (M + K₂) := by ac_rfl
  rwa [heq]

/-! ### Semantic Admissibility of Exponential Rules -/

/-- Generalized negated-bang elimination for a multiset `Ω` of `!`-formulas: if every structural
multiset `S` supporting `Ω` in every extension `C ⊇ B` forces `⊩_C^{M, S} ⊥`, then `Ω ⊩_B^M ⊥`. -/
theorem contextSupports_bot_of_structural_bang_multiset (B : Base At Atom)
    {Ω : Multiset (Formula Atom)} {M : Multiset Atom}
    (hΩ : ∀ ψ ∈ Ω, ∃ α, ψ = Formula.bang α)
    (h : ∀ C : Base At Atom, B.IsExtension C →
      ∀ S : Multiset Atom, B.IsStructuralMultiset S →
        C.SupportsMultiset S Ω → C.Supports (M + S) .bot) :
    B.ContextSupports Ω M .bot := by
  induction Ω using Multiset.induction_on generalizing B M with
  | empty =>
    rw [contextSupports_zero_iff]
    simpa using h B B.isExtension_refl 0 B.isStructuralMultiset_zero .empty
  | cons ψ Ω ih =>
    rcases hΩ ψ (Multiset.mem_cons_self ψ Ω) with ⟨α, rfl⟩
    have hΩ' : ∀ χ ∈ Ω, ∃ β, χ = Formula.bang β :=
      fun χ hχ ↦ hΩ χ (Multiset.mem_cons_of_mem hχ)
    have hperp : B.ContextSupports Ω M α.bang.perp := by
      rw [B.contextSupports_bang_perp_bang_iff Ω M α]
      intro C hBC S₁ hS₁ hα
      refine ih C hΩ' ?_
      intro D hCD S₂ hS₂C hS₂
      have hS₂B : B.IsStructuralMultiset S₂ := (hBC.isStructuralMultiset_iff S₂).mp hS₂C
      have hS₁₂B : B.IsStructuralMultiset (S₁ + S₂) :=
        (B.isStructuralMultiset_add).mpr ⟨hS₁, hS₂B⟩
      have hS₁D : D.IsStructuralMultiset S₁ :=
        ((hBC.trans hCD).isStructuralMultiset_iff S₁).mpr hS₁
      have hαbang : D.Supports S₁ α.bang :=
        D.supports_bang_of_isStructuralMultiset hS₁D (hα.mono hCD)
      have hbot := h D (hBC.trans hCD) (S₁ + S₂) hS₁₂B (.cons hαbang hS₂)
      have heq : S₁ + M + S₂ = M + (S₁ + S₂) := by ac_rfl
      rwa [heq]
    rw [contextSupports_def] at hperp ⊢
    intro C hBC K hK
    rw [supportsMultiset_cons_iff] at hK
    rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
    have hK₂p : C.Supports (M + K₂) α.bang.perp := hperp C hBC K₂ hK₂
    rw [supports_perp_iff, contextSupports_singleton_iff] at hK₂p
    have hbot := hK₂p C C.isExtension_refl K₁ hK₁
    have heq : M + (K₁ + K₂) = M + K₂ + K₁ := by ac_rfl
    rwa [heq]

/-- Semantic multiset promotion: if every formula in `Γ` is a `!`-formula and `Γ ⊩_B^∅ φ`, then
`Γ ⊩_B^∅ !φ`. -/
theorem ContextSupports.bangIntro_multiset {B : Base At Atom}
    {Γ : Multiset (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ ψ ∈ Γ, ∃ α, ψ = Formula.bang α)
    (h : B.ContextSupports Γ 0 φ) :
    B.ContextSupports Γ 0 φ.bang := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  rw [zero_add, supports_bang_iff]
  intro D hCD M hM
  have hΓM : D.ContextSupports Γ M .bot := by
    refine D.contextSupports_bot_of_structural_bang_multiset hΓ ?_
    intro E hDE S hSD hS
    have hφ : E.Supports S φ := by
      simpa using h E ((hBC.trans hCD).trans hDE) S hS
    have hSC : C.IsStructuralMultiset S := (hCD.isStructuralMultiset_iff S).mp hSD
    have hbot := hM E hDE S hSC hφ
    rwa [add_comm]
  rw [contextSupports_def] at hΓM
  have hbot := hΓM D D.isExtension_refl K (hK.mono hCD)
  rwa [add_comm]

/-- Semantic promotion (`!I`): if `Γ_i ⊩_B^{L_i} !ψ_i` and `!ψ_1, ..., !ψ_n ⊩_B^∅ φ`, then
`Γ_1, ..., Γ_n ⊩_B^{L_1, ..., L_n} !φ`. -/
theorem ContextSupports.bangIntro {B : Base At Atom}
    {Γs : List (Multiset (Formula Atom))} {Ls : List (Multiset Atom)}
    {ψs : List (Formula Atom)} {φ : Formula Atom}
    (hΓ : Γs.length = ψs.length) (hL : Ls.length = ψs.length)
    (hprem : ∀ i : Fin ψs.length,
      B.ContextSupports (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hΓ.symm))
        (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hL.symm)) (ψs[i.1]'i.2).bang)
    (hbody : B.ContextSupports (Multiset.ofList (ψs.map Formula.bang)) 0 φ) :
    B.ContextSupports Γs.sum Ls.sum φ.bang := by
  have hbangs : ∀ χ ∈ Multiset.ofList (ψs.map Formula.bang), ∃ α, χ = Formula.bang α := by
    intro χ hχ
    rw [Multiset.mem_coe, List.mem_map] at hχ
    rcases hχ with ⟨α, _, rfl⟩
    exact ⟨α, rfl⟩
  have hprom : B.ContextSupports (Multiset.ofList (ψs.map Formula.bang)) 0 φ.bang :=
    hbody.bangIntro_multiset hbangs
  have hΓ' : Γs.length = (ψs.map Formula.bang).length := by simpa using hΓ
  have hL' : Ls.length = (ψs.map Formula.bang).length := by simpa using hL
  have hres :=
    ContextSupports.cut_list (B := B) (Γs := Γs) (Ls := Ls) (αs := ψs.map Formula.bang)
      (Δ := 0) (M := 0) hΓ' hL'
      (fun i ↦ by
        have hi : i.1 < ψs.length := by simpa using i.2
        simpa using hprem ⟨i.1, hi⟩)
      (by simpa using hprom)
  simpa using hres

/-- Semantic dereliction (`!E`): if `Γ ⊩_B^L !φ`, then `Γ ⊩_B^L φ`. -/
theorem ContextSupports.bangElim {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ : Formula Atom}
    (h : B.ContextSupports Γ L φ.bang) :
    B.ContextSupports Γ L φ := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  have hbang : C.Supports (L + K) φ.bang := h C hBC K hK
  apply C.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro D hCD M hM
  rw [supports_perp_iff, contextSupports_singleton_iff] at hM
  rw [supports_bang_iff] at hbang
  refine hbang D hCD M (fun E hDE S _ hSφ ↦ ?_)
  have hbot := hM E hDE S hSφ
  rwa [add_comm]

/-- Semantic exponential weakening (`Wk`): if `Γ ⊩_B^L !φ` and `Δ ⊩_B^M ψ`, then
`Γ, Δ ⊩_B^{L, M} ψ`. -/
theorem ContextSupports.wk_bang {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {φ ψ : Formula Atom}
    (h1 : B.ContextSupports Γ L φ.bang) (h2 : B.ContextSupports Δ M ψ) :
    B.ContextSupports (Γ + Δ) (L + M) ψ := by
  rw [contextSupports_def] at h1 h2 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have h1' : C.Supports (L + K₁) φ.bang := h1 C hBC K₁ hK₁
  have h2' : C.Supports (M + K₂) ψ := h2 C hBC K₂ hK₂
  apply C.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro D hCD N hN
  rw [supports_perp_iff, contextSupports_singleton_iff] at hN
  have hbot : D.Supports (N + (M + K₂)) .bot := hN D D.isExtension_refl (M + K₂) (h2'.mono hCD)
  rw [supports_bang_iff] at h1'
  have hres : D.Supports ((L + K₁) + (N + (M + K₂))) .bot := by
    refine h1' D hCD (N + (M + K₂)) (fun E hDE S hSC _ ↦ ?_)
    have hSE : E.IsStructuralMultiset S := ((hCD.trans hDE).isStructuralMultiset_iff S).mpr hSC
    exact (hbot.mono hDE).wk_of_isStructuralMultiset hSE
  have heq : L + M + (K₁ + K₂) + N = (L + K₁) + (N + (M + K₂)) := by ac_rfl
  rwa [heq]

/-- Every single `!`-formula semantically weakens to `1`: `!φ ⊩_B^∅ 1`. -/
theorem ContextSupports.wk_bang_one (B : Base At Atom) (φ : Formula Atom) :
    B.ContextSupports {φ.bang} 0 .one := by
  have h := (B.contextSupports_self φ.bang).wk_bang (ContextSupports.oneIntro B)
  simpa using h

/-- Every multiset `Γ` of `!`-formulas semantically weakens to `1`: `Γ ⊩_B^∅ 1`. -/
theorem ContextSupports.wk_bang_multiset (B : Base At Atom) {Γ : Multiset (Formula Atom)}
    (hΓ : ∀ ψ ∈ Γ, ∃ α, ψ = Formula.bang α) :
    B.ContextSupports Γ 0 .one := by
  induction Γ using Multiset.induction_on with
  | empty => exact ContextSupports.oneIntro B
  | cons ψ Γ ih =>
    rcases hΓ ψ (Multiset.mem_cons_self ψ Γ) with ⟨α, rfl⟩
    have hΓ' : ∀ χ ∈ Γ, ∃ β, χ = Formula.bang β :=
      fun χ hχ ↦ hΓ χ (Multiset.mem_cons_of_mem hχ)
    have h := (B.contextSupports_self α.bang).wk_bang (ih hΓ')
    simpa [Multiset.singleton_add] using h

/-- Semantic exponential contraction (`Ctr`): if `Γ ⊩_B^L !φ` and `!φ, !φ, Δ ⊩_B^M ψ`, then
`Γ, Δ ⊩_B^{L, M} ψ`. -/
theorem ContextSupports.ctr_bang {B : Base At Atom} {Γ Δ : Multiset (Formula Atom)}
    {L M : Multiset Atom} {φ ψ : Formula Atom}
    (h1 : B.ContextSupports Γ L φ.bang)
    (h2 : B.ContextSupports (φ.bang ::ₘ φ.bang ::ₘ Δ) M ψ) :
    B.ContextSupports (Γ + Δ) (L + M) ψ := by
  rw [contextSupports_def] at h1 h2 ⊢
  intro C hBC K hK
  rw [supportsMultiset_add_iff] at hK
  rcases hK with ⟨K₁, K₂, rfl, hK₁, hK₂⟩
  have h1' : C.Supports (L + K₁) φ.bang := h1 C hBC K₁ hK₁
  apply C.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro D hCD N hN
  rw [supports_perp_iff, contextSupports_singleton_iff] at hN
  have hperp : D.Supports (M + K₂ + N) φ.bang.perp := by
    rw [supports_perp_bang_iff]
    intro E hDE S hSD hSφ
    have hSE : E.IsStructuralMultiset S := (hDE.isStructuralMultiset_iff S).mpr hSD
    have hSbang : E.Supports S φ.bang := E.supports_bang_of_isStructuralMultiset hSE hSφ
    have hψ : E.Supports (M + (S + (S + K₂))) ψ :=
      h2 E ((hBC.trans hCD).trans hDE) (S + (S + K₂))
        (.cons hSbang (.cons hSbang (hK₂.mono (hCD.trans hDE))))
    have hbot : E.Supports (N + (M + (S + (S + K₂)))) .bot :=
      hN E hDE (M + (S + (S + K₂))) hψ
    have hbot' : E.Supports (S + S + (M + K₂ + N)) .bot := by
      have heq : S + S + (M + K₂ + N) = N + (M + (S + (S + K₂))) := by ac_rfl
      rwa [heq]
    exact hbot'.ctr_of_isStructuralMultiset hSE
  rw [supports_perp_iff, contextSupports_singleton_iff] at hperp
  have hres := hperp D D.isExtension_refl (L + K₁) (h1'.mono hCD)
  have heq : L + M + (K₁ + K₂) + N = M + K₂ + N + (L + K₁) := by ac_rfl
  rwa [heq]

/-- Semantic multiset contraction: if every formula in `Ω` is a `!`-formula and
`Δ, Ω, Ω ⊩_B^∅ φ`, then `Δ, Ω ⊩_B^∅ φ`. -/
theorem ContextSupports.ctr_bang_multiset {B : Base At Atom}
    {Δ Ω : Multiset (Formula Atom)} {φ : Formula Atom}
    (hΩ : ∀ ψ ∈ Ω, ∃ α, ψ = Formula.bang α)
    (h : B.ContextSupports (Δ + Ω + Ω) 0 φ) :
    B.ContextSupports (Δ + Ω) 0 φ := by
  induction Ω using Multiset.induction_on generalizing Δ with
  | empty => simpa using h
  | cons ψ Ω ih =>
    rcases hΩ ψ (Multiset.mem_cons_self ψ Ω) with ⟨α, rfl⟩
    have hΩ' : ∀ χ ∈ Ω, ∃ β, χ = Formula.bang β :=
      fun χ hχ ↦ hΩ χ (Multiset.mem_cons_of_mem hχ)
    have h' : B.ContextSupports (α.bang ::ₘ α.bang ::ₘ (Δ + Ω + Ω)) 0 φ := by
      have heq :
          α.bang ::ₘ α.bang ::ₘ (Δ + Ω + Ω) = Δ + (α.bang ::ₘ Ω) + (α.bang ::ₘ Ω) := by
        simp only [← Multiset.singleton_add]
        ac_rfl
      rwa [heq]
    have hctr : B.ContextSupports ((α.bang ::ₘ Δ) + Ω + Ω) 0 φ := by
      have h1 := (B.contextSupports_self α.bang).ctr_bang h'
      have heq : {α.bang} + (Δ + Ω + Ω) = (α.bang ::ₘ Δ) + Ω + Ω := by
        simp only [← Multiset.singleton_add]
        ac_rfl
      simpa [heq] using h1
    have hres := ih hΩ' hctr
    have heq : (α.bang ::ₘ Δ) + Ω = Δ + (α.bang ::ₘ Ω) := by
      simp only [← Multiset.singleton_add]
      ac_rfl
    rwa [heq] at hres

/-- Semantic why-not introduction (`?I`): if `Γ ⊩_B^L φ`, then `Γ ⊩_B^L ?φ`. -/
theorem ContextSupports.questIntro {B : Base At Atom} {Γ : Multiset (Formula Atom)}
    {L : Multiset Atom} {φ : Formula Atom}
    (h : B.ContextSupports Γ L φ) :
    B.ContextSupports Γ L φ.quest := by
  rw [contextSupports_def] at h ⊢
  intro C hBC K hK
  have hφ : C.Supports (L + K) φ := h C hBC K hK
  rw [supports_quest_iff]
  intro D hCD S _ hS
  rw [contextSupports_singleton_iff] at hS
  exact hS D D.isExtension_refl (L + K) (hφ.mono hCD)

/-- Semantic why-not elimination on a `!`-multiset context: if every formula in `Ω` is a
`!`-formula, `χ = ⊥` or `χ = ?δ`, and `φ, Ω ⊩_B^∅ χ`, then `?φ, Ω ⊩_B^∅ χ`. -/
theorem ContextSupports.questElim_multiset {B : Base At Atom}
    {Ω : Multiset (Formula Atom)} {φ χ : Formula Atom}
    (hΩ : ∀ ψ ∈ Ω, ∃ α, ψ = Formula.bang α)
    (hχ : χ = .bot ∨ ∃ δ, χ = Formula.quest δ)
    (hbody : B.ContextSupports (φ ::ₘ Ω) 0 χ) :
    B.ContextSupports (φ.quest ::ₘ Ω) 0 χ := by
  rcases hχ with rfl | ⟨δ, rfl⟩
  · rw [contextSupports_def] at hbody ⊢
    intro C hBC K hK
    rw [zero_add]
    rw [supportsMultiset_cons_iff] at hK
    rcases hK with ⟨K₁, K₂, rfl, hq, hK₂⟩
    have hΩK₁ : C.ContextSupports Ω K₁ .bot := by
      refine C.contextSupports_bot_of_structural_bang_multiset hΩ ?_
      intro D hCD S hSC hS
      have hφbot : D.ContextSupports {φ} S .bot := by
        rw [contextSupports_singleton_iff]
        intro E hDE N hN
        have hbot : E.Supports (0 + (N + S)) .bot :=
          hbody E ((hBC.trans hCD).trans hDE) (N + S) (.cons hN (hS.mono hDE))
        have heq : S + N = 0 + (N + S) := by simp [add_comm]
        rwa [heq]
      rw [supports_quest_iff] at hq
      have hbot := hq D hCD S hSC hφbot
      rwa [add_comm]
    rw [contextSupports_def] at hΩK₁
    exact hΩK₁ C C.isExtension_refl K₂ hK₂
  · rw [contextSupports_def] at hbody ⊢
    intro C hBC K hK
    rw [zero_add, supports_quest_iff]
    rw [supportsMultiset_cons_iff] at hK
    rcases hK with ⟨K₁, K₂, rfl, hq, hK₂⟩
    intro D hCD T hTC hT
    have hΩTK₁ : D.ContextSupports Ω (T + K₁) .bot := by
      refine D.contextSupports_bot_of_structural_bang_multiset hΩ ?_
      intro E hDE S hSD hS
      have hSC : C.IsStructuralMultiset S := (hCD.isStructuralMultiset_iff S).mp hSD
      have hTSC : C.IsStructuralMultiset (T + S) := (C.isStructuralMultiset_add).mpr ⟨hTC, hSC⟩
      have hφbot : E.ContextSupports {φ} (T + S) .bot := by
        rw [contextSupports_singleton_iff]
        intro F hEF M hM
        have hqδ : F.Supports (0 + (M + S)) δ.quest :=
          hbody F (((hBC.trans hCD).trans hDE).trans hEF) (M + S)
            (.cons hM (hS.mono hEF))
        rw [zero_add, supports_quest_iff] at hqδ
        have hTF : F.IsStructuralMultiset T :=
          (((hCD.trans hDE).trans hEF).isStructuralMultiset_iff T).mpr hTC
        have hbot := hqδ F F.isExtension_refl T hTF (hT.mono (hDE.trans hEF))
        have heq : T + S + M = T + (M + S) := by ac_rfl
        rwa [heq]
      rw [supports_quest_iff] at hq
      have hbot := hq E (hCD.trans hDE) (T + S) hTSC hφbot
      have heq : T + K₁ + S = T + S + K₁ := by ac_rfl
      rwa [heq]
    rw [contextSupports_def] at hΩTK₁
    have hbot := hΩTK₁ D D.isExtension_refl K₂ (hK₂.mono hCD)
    have heq : T + (K₁ + K₂) = T + K₁ + K₂ := by ac_rfl
    rwa [heq]

/-- Semantic why-not elimination (`?E`): if `Γ ⊩_B^L ?φ`, `Δ_i ⊩_B^{M_i} !ψ_i`, and
`φ, !ψ_1, ..., !ψ_n ⊩_B^∅ χ` with `χ = ⊥` or `χ = ?δ`, then
`Γ, Δ_1, ..., Δ_n ⊩_B^{L, M_1, ..., M_n} χ`. -/
theorem ContextSupports.questElim {B : Base At Atom}
    {Γ : Multiset (Formula Atom)} {L : Multiset Atom}
    {Δs : List (Multiset (Formula Atom))} {Ms : List (Multiset Atom)}
    {ψs : List (Formula Atom)} {φ χ : Formula Atom}
    (hΔ : Δs.length = ψs.length) (hM : Ms.length = ψs.length)
    (hχ : χ = .bot ∨ ∃ δ, χ = Formula.quest δ)
    (hq : B.ContextSupports Γ L φ.quest)
    (hprem : ∀ i : Fin ψs.length,
      B.ContextSupports (Δs[i.1]'(Nat.lt_of_lt_of_eq i.2 hΔ.symm))
        (Ms[i.1]'(Nat.lt_of_lt_of_eq i.2 hM.symm)) (ψs[i.1]'i.2).bang)
    (hbody : B.ContextSupports (φ ::ₘ Multiset.ofList (ψs.map Formula.bang)) 0 χ) :
    B.ContextSupports (Γ + Δs.sum) (L + Ms.sum) χ := by
  have hbangs : ∀ γ ∈ Multiset.ofList (ψs.map Formula.bang), ∃ α, γ = Formula.bang α := by
    intro γ hγ
    rw [Multiset.mem_coe, List.mem_map] at hγ
    rcases hγ with ⟨α, _, rfl⟩
    exact ⟨α, rfl⟩
  have hqstep : B.ContextSupports (φ.quest ::ₘ Multiset.ofList (ψs.map Formula.bang)) 0 χ :=
    hbody.questElim_multiset hbangs hχ
  have hcut1 : B.ContextSupports (Multiset.ofList (ψs.map Formula.bang) + Γ) L χ := by
    have h1 := hq.cut hqstep
    simpa [add_comm] using h1
  have hΔ' : Δs.length = (ψs.map Formula.bang).length := by simpa using hΔ
  have hM' : Ms.length = (ψs.map Formula.bang).length := by simpa using hM
  have hres :=
    ContextSupports.cut_list (B := B) (Γs := Δs) (Ls := Ms) (αs := ψs.map Formula.bang)
      (Δ := Γ) (M := L) hΔ' hM'
      (fun i ↦ by
        have hi : i.1 < ψs.length := by simpa using i.2
        simpa using hprem ⟨i.1, hi⟩)
      hcut1
  have hctx : Δs.sum + Γ = Γ + Δs.sum := add_comm _ _
  have hatom : Ms.sum + L = L + Ms.sum := add_comm _ _
  rwa [hctx, hatom] at hres

/-- Semantic exponential De Morgan intersupport: `(?φ)^\bot ⊣⊢_B !(φ^\bot)`. -/
theorem intersupported_perp_quest_bang_perp (B : Base At Atom) (φ : Formula Atom) :
    B.Intersupported φ.quest.perp φ.perp.bang := by
  rw [B.intersupported_iff]
  intro C _ L
  constructor
  · intro h
    rw [supports_perp_iff, contextSupports_singleton_iff] at h
    rw [supports_bang_iff]
    intro D hCD K hK
    have hDq : D.Supports K φ.quest := by
      rw [supports_quest_iff]
      intro E hDE S hSD hS
      have hSC : C.IsStructuralMultiset S := (hCD.isStructuralMultiset_iff S).mp hSD
      exact hK E hDE S hSC ((E.supports_perp_iff S φ).mpr hS)
    exact h D hCD K hDq
  · intro h
    rw [supports_bang_iff] at h
    rw [supports_perp_iff, contextSupports_singleton_iff]
    intro D hCD K hKq
    refine h D hCD K (fun E hDE S hSC hS ↦ ?_)
    rw [supports_quest_iff] at hKq
    have hSD : D.IsStructuralMultiset S := (hCD.isStructuralMultiset_iff S).mpr hSC
    exact hKq E hDE S hSD ((E.supports_perp_iff S φ).mp hS)

/-- Semantic why-not introduction from negated bang assumption: if `!(φ^\bot), Γ ⊩_B^L ⊥`,
then `Γ ⊩_B^L ?φ`. -/
theorem ContextSupports.contextSupports_quest_of_bang_perp_bot {B : Base At Atom}
    {Γ : Multiset (Formula Atom)} {L : Multiset Atom} {φ : Formula Atom}
    (h : B.ContextSupports (φ.perp.bang ::ₘ Γ) L .bot) :
    B.ContextSupports Γ L φ.quest := by
  apply ContextSupports.raa
  have hdual : B.ContextSupports {φ.quest.perp} 0 φ.perp.bang :=
    (B.intersupported_perp_quest_bang_perp φ).1
  have hcut := hdual.cut h
  simpa [Multiset.singleton_add] using hcut

end Base

/-! ### Base-Extension Soundness Theorem -/

private theorem multiset_map_list_sum {α : Type u} {β : Type v} (f : α → β)
    (l : List (Multiset α)) :
    l.sum.map f = (l.map (Multiset.map f)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem list_sum_replicate_zero {Atom : Type v} (n : ℕ) :
    (List.replicate n (0 : Multiset Atom)).sum = 0 := by
  simp

/-- Soundness in an arbitrary atomic base: every derivable inference `Γ ⊢_{LL} φ` is valid in
every base `B`. -/
theorem soundness_in_base {At : Type u} {Atom : Type v} (B : Base At Atom)
    {Γ : Multiset (Formula At)} {φ : Formula At} (h : LLProvable Γ φ) :
    B.IsValidInBase (Γ.map B.interpFormula) (B.interpFormula φ) := by
  rw [B.isValidInBase_def]
  induction h with
  | ax φ =>
    simp
  | cut _ _ ih1 ih2 =>
    have hres := ih1.cut (by simpa only [Multiset.map_cons] using ih2)
    simpa only [Multiset.map_add, add_zero] using hres
  | raa _ ih =>
    exact Base.ContextSupports.raa
      (by simpa only [Multiset.map_cons, Base.interpFormula_perp, Base.interpFormula_bot] using ih)
  | perpIntro _ ih =>
    rw [Base.interpFormula_perp]
    exact Base.ContextSupports.perpIntro
      (by simpa only [Multiset.map_cons, Base.interpFormula_bot] using ih)
  | perpElim _ _ ih1 ih2 =>
    have hres := ih1.perpElim (by simpa only [Base.interpFormula_perp] using ih2)
    simpa only [Multiset.map_add, add_zero, Base.interpFormula_bot] using hres
  | tensorIntro _ _ ih1 ih2 =>
    have hres := ih1.tensorIntro ih2
    simpa only [Multiset.map_add, add_zero, Base.interpFormula_tensor] using hres
  | tensorElim _ _ ih1 ih2 =>
    have hres := Base.ContextSupports.tensorElim
      (by simpa only [Base.interpFormula_tensor] using ih1)
      (by simpa only [Multiset.map_cons] using ih2)
    simpa only [Multiset.map_add, add_zero] using hres
  | oneIntro =>
    simpa only [Multiset.map_zero, Base.interpFormula_one] using Base.ContextSupports.oneIntro B
  | oneElim _ _ ih1 ih2 =>
    have hres := Base.ContextSupports.oneElim
      (by simpa only [Base.interpFormula_one] using ih1) ih2
    simpa only [Multiset.map_add, add_zero] using hres
  | parrIntro _ ih =>
    rw [Base.interpFormula_parr]
    exact Base.ContextSupports.parrIntro
      (by simpa only [Multiset.map_cons, Base.interpFormula_perp, Base.interpFormula_bot] using ih)
  | parrElim _ _ _ ih1 ih2 ih3 =>
    have hres := Base.ContextSupports.parrElim
      (by simpa only [Base.interpFormula_parr] using ih1)
      (by simpa only [Multiset.map_cons, Base.interpFormula_bot] using ih2)
      (by simpa only [Multiset.map_cons] using ih3)
    simpa only [Multiset.map_add, add_zero] using hres
  | withIntro _ _ ih1 ih2 =>
    exact ih1.withIntro ih2
  | withElimLeft _ ih =>
    exact Base.ContextSupports.withElimLeft (by simpa only [Base.interpFormula_withOp] using ih)
  | withElimRight _ ih =>
    exact Base.ContextSupports.withElimRight (by simpa only [Base.interpFormula_withOp] using ih)
  | oplusIntroLeft _ ih =>
    exact ih.oplusIntroLeft
  | oplusIntroRight _ ih =>
    exact ih.oplusIntroRight
  | oplusElim _ _ _ ih1 ih2 ih3 =>
    have hres := Base.ContextSupports.oplusElim
      (by simpa only [Base.interpFormula_oplus] using ih1)
      (by simpa only [Multiset.map_cons] using ih2)
      (by simpa only [Multiset.map_cons] using ih3)
    simpa only [Multiset.map_add, add_zero] using hres
  | topIntro Γ =>
    simpa only [Base.interpFormula_top] using
      Base.ContextSupports.topIntro B (Γ.map B.interpFormula) 0
  | @zeroElim _ Δ χ _ ih =>
    have hres :=
      Base.ContextSupports.zeroElim (Δ := Δ.map B.interpFormula) (M := 0) (χ := B.interpFormula χ)
        (by simpa only [Base.interpFormula_zero] using ih)
    simpa only [Multiset.map_add, add_zero] using hres
  | @bangIntro Γs ψs φ hlen _ _ ihprem ihbody =>
    let Γs' := Γs.map (Multiset.map B.interpFormula)
    let ψs' := ψs.map B.interpFormula
    let Ls : List (Multiset Atom) := List.replicate ψs'.length 0
    have hΓ' : Γs'.length = ψs'.length := by simp [Γs', ψs', hlen]
    have hL' : Ls.length = ψs'.length := by simp [Ls]
    have hprem' :
        ∀ i : Fin ψs'.length,
          B.ContextSupports (Γs'[i.1]'(Nat.lt_of_lt_of_eq i.2 hΓ'.symm))
            (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hL'.symm)) (ψs'[i.1]'i.2).bang := by
      intro i
      have hi : i.1 < ψs.length := by simpa [ψs'] using i.2
      simpa [Γs', ψs', Ls] using ihprem ⟨i.1, hi⟩
    have hbody' : B.ContextSupports (Multiset.ofList (ψs'.map Formula.bang)) 0
        (B.interpFormula φ) := by
      have heq :
          (Multiset.ofList (ψs.map Formula.bang)).map B.interpFormula =
            Multiset.ofList (ψs'.map Formula.bang) := by
        simp [ψs', List.map_map, Function.comp_def]
      rwa [heq] at ihbody
    have hres := Base.ContextSupports.bangIntro hΓ' hL' hprem' hbody'
    rw [list_sum_replicate_zero] at hres
    rw [multiset_map_list_sum, B.interpFormula_bang]
    exact hres
  | bangElim _ ih =>
    exact Base.ContextSupports.bangElim (by simpa only [Base.interpFormula_bang] using ih)
  | wk _ _ ih1 ih2 =>
    have hres := Base.ContextSupports.wk_bang
      (by simpa only [Base.interpFormula_bang] using ih1) ih2
    simpa only [Multiset.map_add, add_zero] using hres
  | ctr _ _ ih1 ih2 =>
    have hres := Base.ContextSupports.ctr_bang
      (by simpa only [Base.interpFormula_bang] using ih1)
      (by simpa only [Multiset.map_cons, Base.interpFormula_bang] using ih2)
    simpa only [Multiset.map_add, add_zero] using hres
  | questIntro _ ih =>
    exact ih.questIntro
  | @questElim Γ Δs ψs φ χ hlen hχ _ _ _ ihq ihprem ihbody =>
    let Δs' := Δs.map (Multiset.map B.interpFormula)
    let ψs' := ψs.map B.interpFormula
    let Ms : List (Multiset Atom) := List.replicate ψs'.length 0
    have hΔ' : Δs'.length = ψs'.length := by simp [Δs', ψs', hlen]
    have hM' : Ms.length = ψs'.length := by simp [Ms]
    have hχ' : B.interpFormula χ = .bot ∨ ∃ δ, B.interpFormula χ = Formula.quest δ := by
      rcases hχ with rfl | ⟨δ, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨B.interpFormula δ, rfl⟩
    have hprem' :
        ∀ i : Fin ψs'.length,
          B.ContextSupports (Δs'[i.1]'(Nat.lt_of_lt_of_eq i.2 hΔ'.symm))
            (Ms[i.1]'(Nat.lt_of_lt_of_eq i.2 hM'.symm)) (ψs'[i.1]'i.2).bang := by
      intro i
      have hi : i.1 < ψs.length := by simpa [ψs'] using i.2
      simpa [Δs', ψs', Ms] using ihprem ⟨i.1, hi⟩
    have hbody' :
        B.ContextSupports (B.interpFormula φ ::ₘ Multiset.ofList (ψs'.map Formula.bang)) 0
          (B.interpFormula χ) := by
      have heq :
          (φ ::ₘ Multiset.ofList (ψs.map Formula.bang)).map B.interpFormula =
            B.interpFormula φ ::ₘ Multiset.ofList (ψs'.map Formula.bang) := by
        simp [ψs', List.map_map, Function.comp_def]
      rwa [heq] at ihbody
    have hres :=
      Base.ContextSupports.questElim hΔ' hM' hχ' (by simpa using ihq) hprem' hbody'
    rw [list_sum_replicate_zero, add_zero] at hres
    rw [Multiset.map_add, multiset_map_list_sum]
    exact hres
  | perpQuestToBangPerp φ =>
    simpa using (B.intersupported_perp_quest_bang_perp (B.interpFormula φ)).1

/-- Base-extension soundness of Classical Linear Logic: if `Γ ⊢_{LL} φ`, then `Γ ⊩ φ`. -/
theorem soundness {At : Type u} {Γ : Multiset (Formula At)} {φ : Formula At}
    (h : LLProvable Γ φ) : IsValidInference Γ φ :=
  fun _ B ↦ soundness_in_base B h

end Papers.arxiv_2606_13855
