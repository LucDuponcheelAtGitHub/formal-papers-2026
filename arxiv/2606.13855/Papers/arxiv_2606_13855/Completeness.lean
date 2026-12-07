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
public import Papers.arxiv_2606_13855.Soundness

/-!
# Simulation Base and Base-Extension Completeness for Classical Linear Logic

This module formalizes the simulation base construction, the classification of its structural
atoms, the completeness lemma, and the base-extension completeness theorem from Appendix A of
Ekaterina Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)*
(`arXiv:2606.13855v2`), together with the combined soundness-and-completeness characterization
under standard Lean axioms:

- The simulation rule predicate `IsSimulationRule` and the atomic simulation base
  `simulationBase At : Base At (Formula At)` over atom carrier `Formula At`, encoding all
  multiplicative-additive linear logic (MALL) rules, the exponential rules (`!I`, `!E`, `Wk`,
  `Ctr`, `?I`, `?E`), `Ax`, `Subs`, and `Raa`.
- Faithful translation of atomic derivations in `simulationBase At` to Classical Linear Logic
  natural deduction proofs (`derives_simulationBase_imp_llProvable`).
- Exact characterization of structural atoms in `simulationBase At`
  (`isStructural_simulationBase_iff`, `isStructural_simulationBase_iff_shape`): an atom `q` is
  structural in `simulationBase At` if and only if `q = !β` or `q = (?β)^\bot` for some `β`.
- The completeness lemma (`supports_iff_derives_of_simulationBase_isExtension`): for every
  extension `B` of `simulationBase At`, every multiset `L`, and every formula `φ`,
  `B.Supports L ((simulationBase At).interpFormula φ) ↔ B.Derives L φ`.
- Base-extension completeness (`completeness`) and the combined characterization
  (`llProvable_iff_isValidInference`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_13855.IsSimulationRule`
- `Papers.arxiv_2606_13855.simulationBase`
- `Papers.arxiv_2606_13855.derives_simulationBase_imp_llProvable`
- `Papers.arxiv_2606_13855.isStructural_simulationBase_iff`,
  `Papers.arxiv_2606_13855.isStructural_simulationBase_iff_shape`
- `Papers.arxiv_2606_13855.supports_iff_derives_of_simulationBase_isExtension`
- `Papers.arxiv_2606_13855.completeness`,
  `Papers.arxiv_2606_13855.llProvable_iff_isValidInference`

## Source correspondence

- `arxiv_main.tex`:
  - Definition A.11 (Simulation base, lines 1030–1091): `IsSimulationRule`, `simulationBase`
  - Lemma A.12 (lines 1093–1121): `isStructural_simulationBase_iff`,
    `isStructural_simulationBase_iff_shape`
  - Lemma A.13 (Completeness lemma, lines 1124–1209):
    `supports_iff_derives_of_simulationBase_isExtension`
  - Theorem A.14 (Completeness, lines 1211–1217): `completeness`,
    `llProvable_iff_isValidInference`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13855

universe u

/-! ### Simulation Base Definition -/

/-- Atomic inference rules of the simulation base over the atom carrier `Formula At`, encoding the
natural deduction rules of Classical Linear Logic together with `Ax`, `Subs`, and `Raa`. -/
inductive IsSimulationRule {At : Type u} : Rule (Formula At) → Prop
  /-- Identity axiom `Ax`: `φ ⊢ φ`. -/
  | ax (φ : Formula At) : IsSimulationRule (Rule.ax φ)
  /-- Atomic substitution `Subs`: from `K ⊢ φ` and `L; φ ⊢ ψ`, derive `K, L ⊢ ψ`. -/
  | subs (K L : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule (Rule.subs K L φ ψ)
  /-- Reductio ad absurdum `Raa`: from `L; φ^\bot ⊢ ⊥`, derive `L ⊢ φ`. -/
  | raa (L : Multiset (Formula At)) (φ : Formula At) :
      IsSimulationRule ⟨[⟨L, {φ.perp}, .bot⟩], L, φ⟩
  /-- Linear negation introduction: from `L; φ ⊢ ⊥`, derive `L ⊢ φ^\bot`. -/
  | perpIntro (L : Multiset (Formula At)) (φ : Formula At) :
      IsSimulationRule ⟨[⟨L, {φ}, .bot⟩], L, φ.perp⟩
  /-- Linear negation elimination: from `L ⊢ φ` and `K ⊢ φ^\bot`, derive `L, K ⊢ ⊥`. -/
  | perpElim (L K : Multiset (Formula At)) (φ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L φ, Sequent.ofCtx K φ.perp], L + K, .bot⟩
  /-- Tensor introduction: from `L ⊢ φ` and `K ⊢ ψ`, derive `L, K ⊢ φ ⊗ ψ`. -/
  | tensorIntro (L K : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L φ, Sequent.ofCtx K ψ], L + K, φ.tensor ψ⟩
  /-- Tensor elimination: from `L ⊢ φ ⊗ ψ` and `K; φ, ψ ⊢ χ`, derive `L, K ⊢ χ`. -/
  | tensorElim (L K : Multiset (Formula At)) (φ ψ χ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L (φ.tensor ψ), ⟨K, φ ::ₘ {ψ}, χ⟩], L + K, χ⟩
  /-- Multiplicative unit introduction: `⊢ 1`. -/
  | oneIntro : IsSimulationRule ⟨[], 0, .one⟩
  /-- Multiplicative unit elimination: from `L ⊢ 1` and `K ⊢ χ`, derive `L, K ⊢ χ`. -/
  | oneElim (L K : Multiset (Formula At)) (χ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L .one, Sequent.ofCtx K χ], L + K, χ⟩
  /-- Par introduction: from `L; φ^\bot, ψ^\bot ⊢ ⊥`, derive `L ⊢ φ ⅋ ψ`. -/
  | parrIntro (L : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule ⟨[⟨L, φ.perp ::ₘ {ψ.perp}, .bot⟩], L, φ.parr ψ⟩
  /-- Par elimination: from `L ⊢ φ ⅋ ψ`, `K; φ ⊢ ⊥`, and `M; ψ ⊢ χ`, derive `L, K, M ⊢ χ`. -/
  | parrElim (L K M : Multiset (Formula At)) (φ ψ χ : Formula At) :
      IsSimulationRule
        ⟨[Sequent.ofCtx L (φ.parr ψ), ⟨K, {φ}, .bot⟩, ⟨M, {ψ}, χ⟩], L + K + M, χ⟩
  /-- Additive conjunction introduction: from `L ⊢ φ` and `L ⊢ ψ`, derive `L ⊢ φ & ψ`. -/
  | withIntro (L : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L φ, Sequent.ofCtx L ψ], L, φ.withOp ψ⟩
  /-- Left additive conjunction elimination: from `L ⊢ φ & ψ`, derive `L ⊢ φ`. -/
  | withElimLeft (L : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L (φ.withOp ψ)], L, φ⟩
  /-- Right additive conjunction elimination: from `L ⊢ φ & ψ`, derive `L ⊢ ψ`. -/
  | withElimRight (L : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L (φ.withOp ψ)], L, ψ⟩
  /-- Left additive disjunction introduction: from `L ⊢ φ`, derive `L ⊢ φ ⊕ ψ`. -/
  | oplusIntroLeft (L : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L φ], L, φ.oplus ψ⟩
  /-- Right additive disjunction introduction: from `L ⊢ ψ`, derive `L ⊢ φ ⊕ ψ`. -/
  | oplusIntroRight (L : Multiset (Formula At)) (φ ψ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L ψ], L, φ.oplus ψ⟩
  /-- Additive disjunction elimination: from `L ⊢ φ ⊕ ψ`, `K; φ ⊢ χ`, and `K; ψ ⊢ χ`, derive
  `L, K ⊢ χ`. -/
  | oplusElim (L K : Multiset (Formula At)) (φ ψ χ : Formula At) :
      IsSimulationRule
        ⟨[Sequent.ofCtx L (φ.oplus ψ), ⟨K, {φ}, χ⟩, ⟨K, {ψ}, χ⟩], L + K, χ⟩
  /-- Additive truth introduction: `L ⊢ ⊤`. -/
  | topIntro (L : Multiset (Formula At)) : IsSimulationRule ⟨[], L, .top⟩
  /-- Additive falsity elimination: from `L ⊢ 0`, derive `L, K ⊢ χ`. -/
  | zeroElim (L K : Multiset (Formula At)) (χ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L .zero], L + K, χ⟩
  /-- Exponential promotion (`!I`): from `L_i ⊢ s_i` with structural formulas `s_i` and
  `∅; s_1, ..., s_n ⊢ φ`, derive `L_1, ..., L_n ⊢ !φ`. -/
  | bangIntro (Ls : List (Multiset (Formula At))) (ss : List (Formula At)) (φ : Formula At)
      (hlen : Ls.length = ss.length)
      (hstruct : ∀ s ∈ ss, LLProvable.isStructFormula s) :
      IsSimulationRule
        ⟨List.zipWith Sequent.ofCtx Ls ss ++ [⟨0, Multiset.ofList ss, φ⟩], Ls.sum, φ.bang⟩
  /-- Exponential dereliction (`!E`): from `L ⊢ !φ`, derive `L ⊢ φ`. -/
  | bangElim (L : Multiset (Formula At)) (φ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L φ.bang], L, φ⟩
  /-- Exponential weakening (`Wk`) for structural formulas `χ ∈ {!β, (?β)^\bot}`: from `L ⊢ χ`
  and `K ⊢ ψ`, derive `L, K ⊢ ψ`. -/
  | wk (L K : Multiset (Formula At)) (χ ψ : Formula At)
      (hχ : LLProvable.isStructFormula χ) :
      IsSimulationRule (Rule.wk L K χ ψ)
  /-- Exponential contraction (`Ctr`) for structural formulas `χ ∈ {!β, (?β)^\bot}`: from
  `L ⊢ χ` and `K; χ, χ ⊢ ψ`, derive `L, K ⊢ ψ`. -/
  | ctr (L K : Multiset (Formula At)) (χ ψ : Formula At)
      (hχ : LLProvable.isStructFormula χ) :
      IsSimulationRule (Rule.ctr L K χ ψ)
  /-- Why-not introduction (`?I`): from `L ⊢ φ`, derive `L ⊢ ?φ`. -/
  | questIntro (L : Multiset (Formula At)) (φ : Formula At) :
      IsSimulationRule ⟨[Sequent.ofCtx L φ], L, φ.quest⟩
  /-- Why-not elimination (`?E`): from `K ⊢ ?φ`, `L_i ⊢ s_i` with structural formulas `s_i`, and
  `∅; φ, s_1, ..., s_n ⊢ δ` where `δ = ⊥` or `δ = ?α`, derive `K, L_1, ..., L_n ⊢ δ`. -/
  | questElim (K : Multiset (Formula At)) (Ls : List (Multiset (Formula At)))
      (ss : List (Formula At)) (φ δ : Formula At)
      (hlen : Ls.length = ss.length)
      (hstruct : ∀ s ∈ ss, LLProvable.isStructFormula s)
      (hδ : δ = .bot ∨ ∃ α, δ = Formula.quest α) :
      IsSimulationRule
        ⟨[Sequent.ofCtx K φ.quest] ++ List.zipWith Sequent.ofCtx Ls ss ++
          [⟨0, φ ::ₘ Multiset.ofList ss, δ⟩], K + Ls.sum, δ⟩

/-- The simulation base over atomic propositions `At`, with atom carrier `Formula At`, falsity
atom `Formula.bot`, valuation `Formula.atom`, and rule set `{r | IsSimulationRule r}`. -/
@[expose]
def simulationBase (At : Type u) : Base At (Formula At) where
  rules := {r | IsSimulationRule r}
  bot := .bot
  val := Formula.atom
  ax_mem := IsSimulationRule.ax
  subs_mem := IsSimulationRule.subs

/-- The designated falsity atom of `simulationBase At` is `Formula.bot`. -/
@[simp, grind =]
theorem simulationBase_bot (At : Type u) : (simulationBase At).bot = .bot := rfl

/-- The valuation of `simulationBase At` is `Formula.atom`. -/
@[simp, grind =]
theorem simulationBase_val (At : Type u) : (simulationBase At).val = Formula.atom := rfl

/-- Membership in `(simulationBase At).rules` is equivalent to `IsSimulationRule`. -/
@[simp, grind =]
theorem mem_simulationBase_rules_iff {At : Type u} (r : Rule (Formula At)) :
    r ∈ (simulationBase At).rules ↔ IsSimulationRule r := by rfl

/-! ### Soundness of the Simulation Base with Respect to `LLProvable` -/

private theorem mem_zipWith_of_getElem {α β γ : Type u} (f : α → β → γ)
    (as : List α) (bs : List β) (hlen : as.length = bs.length) (i : Fin bs.length) :
    f (as[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (bs[i.1]'i.2) ∈ List.zipWith f as bs := by
  have hi : i.1 < (List.zipWith f as bs).length := by
    simp [List.length_zipWith, hlen]
  have hget : (List.zipWith f as bs)[i.1]'hi =
      f (as[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (bs[i.1]'i.2) := by
    simp [List.getElem_zipWith]
  rw [← hget]
  exact List.getElem_mem hi

/-- Every atomic derivation `L ⊢_{𝒰} φ` in `simulationBase At` yields a natural deduction proof
`L ⊢_{LL} φ` in Classical Linear Logic. -/
theorem derives_simulationBase_imp_llProvable {At : Type u} {L : Multiset (Formula At)}
    {φ : Formula At} (h : (simulationBase At).Derives L φ) : LLProvable L φ := by
  induction h with
  | ax φ => exact .ax φ
  | rule r hr _ ih =>
    rw [mem_simulationBase_rules_iff] at hr
    cases hr with
    | ax φ => exact .ax φ
    | subs K L φ ψ =>
      have h1 : LLProvable K φ := by
        simpa using ih (Sequent.ofCtx K φ) (by simp)
      have h2 : LLProvable (φ ::ₘ L) ψ := by
        have h' := ih ⟨L, {φ}, ψ⟩ (by simp)
        rwa [add_comm, Multiset.singleton_add] at h'
      exact h1.cut h2
    | raa L φ =>
      have h1 : LLProvable (φ.perp ::ₘ L) .bot := by
        have h' := ih ⟨L, {φ.perp}, .bot⟩ (by simp)
        rwa [add_comm, Multiset.singleton_add] at h'
      exact .raa h1
    | perpIntro L φ =>
      have h1 : LLProvable (φ ::ₘ L) .bot := by
        have h' := ih ⟨L, {φ}, .bot⟩ (by simp)
        rwa [add_comm, Multiset.singleton_add] at h'
      exact .perpIntro h1
    | perpElim L K φ =>
      have h1 : LLProvable L φ := by
        simpa using ih (Sequent.ofCtx L φ) (by simp)
      have h2 : LLProvable K φ.perp := by
        simpa using ih (Sequent.ofCtx K φ.perp) (by simp)
      exact .perpElim h1 h2
    | tensorIntro L K φ ψ =>
      have h1 : LLProvable L φ := by
        simpa using ih (Sequent.ofCtx L φ) (by simp)
      have h2 : LLProvable K ψ := by
        simpa using ih (Sequent.ofCtx K ψ) (by simp)
      exact .tensorIntro h1 h2
    | tensorElim L K φ ψ χ =>
      have h1 : LLProvable L (φ.tensor ψ) := by
        simpa using ih (Sequent.ofCtx L (φ.tensor ψ)) (by simp)
      have h2 : LLProvable (φ ::ₘ ψ ::ₘ K) χ := by
        have h' := ih ⟨K, φ ::ₘ {ψ}, χ⟩ (by simp)
        have heq : K + (φ ::ₘ {ψ}) = φ ::ₘ ψ ::ₘ K := by
          simp only [← Multiset.singleton_add]
          ac_rfl
        rwa [heq] at h'
      exact .tensorElim h1 h2
    | oneIntro => exact .oneIntro
    | oneElim L K χ =>
      have h1 : LLProvable L .one := by
        simpa using ih (Sequent.ofCtx L .one) (by simp)
      have h2 : LLProvable K χ := by
        simpa using ih (Sequent.ofCtx K χ) (by simp)
      exact .oneElim h1 h2
    | parrIntro L φ ψ =>
      have h1 : LLProvable (φ.perp ::ₘ ψ.perp ::ₘ L) .bot := by
        have h' := ih ⟨L, φ.perp ::ₘ {ψ.perp}, .bot⟩ (by simp)
        have heq : L + (φ.perp ::ₘ {ψ.perp}) = φ.perp ::ₘ ψ.perp ::ₘ L := by
          simp only [← Multiset.singleton_add]
          ac_rfl
        rwa [heq] at h'
      exact .parrIntro h1
    | parrElim L K M φ ψ χ =>
      have h1 : LLProvable L (φ.parr ψ) := by
        simpa using ih (Sequent.ofCtx L (φ.parr ψ)) (by simp)
      have h2 : LLProvable (φ ::ₘ K) .bot := by
        have h' := ih ⟨K, {φ}, .bot⟩ (by simp)
        rwa [add_comm, Multiset.singleton_add] at h'
      have h3 : LLProvable (ψ ::ₘ M) χ := by
        have h' := ih ⟨M, {ψ}, χ⟩ (by simp)
        rwa [add_comm, Multiset.singleton_add] at h'
      exact .parrElim h1 h2 h3
    | withIntro L φ ψ =>
      have h1 : LLProvable L φ := by
        simpa using ih (Sequent.ofCtx L φ) (by simp)
      have h2 : LLProvable L ψ := by
        simpa using ih (Sequent.ofCtx L ψ) (by simp)
      exact .withIntro h1 h2
    | withElimLeft L φ ψ =>
      have h1 : LLProvable L (φ.withOp ψ) := by
        simpa using ih (Sequent.ofCtx L (φ.withOp ψ)) (by simp)
      exact .withElimLeft h1
    | withElimRight L φ ψ =>
      have h1 : LLProvable L (φ.withOp ψ) := by
        simpa using ih (Sequent.ofCtx L (φ.withOp ψ)) (by simp)
      exact .withElimRight h1
    | oplusIntroLeft L φ ψ =>
      have h1 : LLProvable L φ := by
        simpa using ih (Sequent.ofCtx L φ) (by simp)
      exact .oplusIntroLeft h1
    | oplusIntroRight L φ ψ =>
      have h1 : LLProvable L ψ := by
        simpa using ih (Sequent.ofCtx L ψ) (by simp)
      exact .oplusIntroRight h1
    | oplusElim L K φ ψ χ =>
      have h1 : LLProvable L (φ.oplus ψ) := by
        simpa using ih (Sequent.ofCtx L (φ.oplus ψ)) (by simp)
      have h2 : LLProvable (φ ::ₘ K) χ := by
        have h' := ih ⟨K, {φ}, χ⟩ (by simp)
        rwa [add_comm, Multiset.singleton_add] at h'
      have h3 : LLProvable (ψ ::ₘ K) χ := by
        have h' := ih ⟨K, {ψ}, χ⟩ (by simp)
        rwa [add_comm, Multiset.singleton_add] at h'
      exact .oplusElim h1 h2 h3
    | topIntro L => exact .topIntro L
    | zeroElim L K χ =>
      have h1 : LLProvable L .zero := by
        simpa using ih (Sequent.ofCtx L .zero) (by simp)
      exact .zeroElim h1
    | bangIntro Ls ss φ hlen hstruct =>
      have hprem :
          ∀ i : Fin ss.length,
            LLProvable (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (ss[i.1]'i.2) := by
        intro i
        have hmem :
            Sequent.ofCtx (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (ss[i.1]'i.2) ∈
              List.zipWith Sequent.ofCtx Ls ss ++ [⟨0, Multiset.ofList ss, φ⟩] :=
          List.mem_append_left _ (mem_zipWith_of_getElem Sequent.ofCtx Ls ss hlen i)
        simpa using ih _ hmem
      have hbody : LLProvable (Multiset.ofList ss) φ := by
        have hmem :
            ⟨0, Multiset.ofList ss, φ⟩ ∈
              List.zipWith Sequent.ofCtx Ls ss ++ [⟨0, Multiset.ofList ss, φ⟩] :=
          List.mem_append_right _ (List.mem_singleton_self _)
        simpa using ih _ hmem
      exact LLProvable.bangIntro_struct hlen hstruct hprem hbody
    | bangElim L φ =>
      have h1 : LLProvable L φ.bang := by
        simpa using ih (Sequent.ofCtx L φ.bang) (by simp)
      exact .bangElim h1
    | wk L K χ ψ hχ =>
      have h1 : LLProvable L χ := by
        simpa using ih (Sequent.ofCtx L χ) (by simp)
      have h2 : LLProvable K ψ := by
        simpa using ih (Sequent.ofCtx K ψ) (by simp)
      exact LLProvable.wk_struct hχ h1 h2
    | ctr L K χ ψ hχ =>
      have h1 : LLProvable L χ := by
        simpa using ih (Sequent.ofCtx L χ) (by simp)
      have h2 : LLProvable (χ ::ₘ χ ::ₘ K) ψ := by
        have h' := ih ⟨K, χ ::ₘ {χ}, ψ⟩ (by simp)
        have heq : K + (χ ::ₘ {χ}) = χ ::ₘ χ ::ₘ K := by
          simp only [← Multiset.singleton_add]
          ac_rfl
        rwa [heq] at h'
      exact LLProvable.ctr_struct hχ h1 h2
    | questIntro L φ =>
      have h1 : LLProvable L φ := by
        simpa using ih (Sequent.ofCtx L φ) (by simp)
      exact .questIntro h1
    | questElim K Ls ss φ δ hlen hstruct hδ =>
      have hq : LLProvable K φ.quest := by
        have hmem :
            Sequent.ofCtx K φ.quest ∈
              [Sequent.ofCtx K φ.quest] ++ List.zipWith Sequent.ofCtx Ls ss ++
                [⟨0, φ ::ₘ Multiset.ofList ss, δ⟩] := by
          simp
        simpa using ih _ hmem
      have hprem :
          ∀ i : Fin ss.length,
            LLProvable (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (ss[i.1]'i.2) := by
        intro i
        have hmem :
            Sequent.ofCtx (Ls[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (ss[i.1]'i.2) ∈
              [Sequent.ofCtx K φ.quest] ++ List.zipWith Sequent.ofCtx Ls ss ++
                [⟨0, φ ::ₘ Multiset.ofList ss, δ⟩] := by
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          exact mem_zipWith_of_getElem Sequent.ofCtx Ls ss hlen i
        simpa using ih _ hmem
      have hbody : LLProvable (φ ::ₘ Multiset.ofList ss) δ := by
        have hmem :
            ⟨0, φ ::ₘ Multiset.ofList ss, δ⟩ ∈
              [Sequent.ofCtx K φ.quest] ++ List.zipWith Sequent.ofCtx Ls ss ++
                [⟨0, φ ::ₘ Multiset.ofList ss, δ⟩] :=
          List.mem_append_right _ (List.mem_singleton_self _)
        simpa using ih _ hmem
      exact LLProvable.questElim_struct hlen hstruct hδ hq hprem hbody

/-! ### Structural Atoms of the Simulation Base -/

private theorem formula_ne_tensor_left {At : Type u} (φ ψ : Formula At) :
    φ ≠ φ.tensor ψ := by
  induction φ generalizing ψ with
  | tensor α β ihα _ =>
    intro h
    exact ihα β (Formula.tensor.inj h).1
  | _ =>
    intro h
    cases h

private theorem isStructFormula_of_ctr_mem_simulationBase {At : Type u} {q : Formula At}
    (h : IsSimulationRule (Rule.ctr 0 0 q .bot)) : LLProvable.isStructFormula q := by
  generalize heq : Rule.ctr (0 : Multiset (Formula At)) 0 q .bot = r at h
  have hprem : r.premises = [Sequent.ofCtx 0 q, ⟨0, q ::ₘ {q}, .bot⟩] := by
    rw [← heq, Rule.premises_ctr]
  have hconcl : r.conclusionAtom = .bot := by
    rw [← heq, Rule.conclusionAtom_ctr]
  cases h with
  | subs K L φ ψ =>
    rw [Rule.premises_subs] at hprem
    simp only [List.cons.injEq, and_true] at hprem
    have hdis : {φ} = q ::ₘ {q} := congrArg Sequent.discharged hprem.2
    have hcard := congrArg Multiset.card hdis
    simp at hcard
  | tensorElim L K φ ψ χ =>
    simp only [List.cons.injEq, and_true] at hprem
    have hq : q = φ.tensor ψ :=
      (Sequent.conclusion_ofCtx 0 q).symm.trans
        ((congrArg Sequent.conclusion hprem.1).symm.trans (Sequent.conclusion_ofCtx L _))
    have hdis : q ::ₘ {q} = φ ::ₘ {ψ} := (congrArg Sequent.discharged hprem.2).symm
    have hmem : φ ∈ q ::ₘ {q} := hdis ▸ Multiset.mem_cons_self φ {ψ}
    have hφq : φ = q := by simpa [Multiset.mem_cons] using hmem
    exact False.elim (formula_ne_tensor_left φ ψ (hφq.trans hq))
  | bangIntro Ls ss φ _ _ =>
    cases hconcl
  | ctr L K χ ψ hχ =>
    rw [Rule.premises_ctr] at hprem
    simp only [List.cons.injEq, and_true] at hprem
    have hq : q = χ :=
      (Sequent.conclusion_ofCtx 0 q).symm.trans
        ((congrArg Sequent.conclusion hprem.1).symm.trans (Sequent.conclusion_ofCtx L χ))
    exact hq ▸ hχ
  | questElim K Ls ss φ δ hlen _ _ =>
    have hplen := congrArg List.length hprem
    simp only [List.length_append, List.length_zipWith, hlen, min_self,
      List.length_cons, List.length_nil] at hplen
    have hss : ss = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hLs : Ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hss
    subst hLs
    simp only [List.zipWith_nil_left, List.append_nil, List.singleton_append,
      List.cons.injEq, and_true] at hprem
    have hdis : φ ::ₘ 0 = q ::ₘ {q} := congrArg Sequent.discharged hprem.2
    have hcard := congrArg Multiset.card hdis
    simp at hcard
  | _ =>
    first
    | (have hplen := congrArg List.length hprem; simp at hplen; done)
    | (simp only [Rule.premises_wk, List.cons.injEq, and_true] at hprem
       have hdis : (0 : Multiset (Formula At)) = q ::ₘ {q} :=
         (Sequent.discharged_ofCtx _ _).symm.trans (congrArg Sequent.discharged hprem.2)
       exact False.elim (Multiset.cons_ne_zero hdis.symm))

/-- Characterization of structural atoms in `simulationBase At`: an atom `q` is structural in
`simulationBase At` if and only if it is a structural formula (`LLProvable.isStructFormula q`). -/
theorem isStructural_simulationBase_iff {At : Type u} (q : Formula At) :
    (simulationBase At).IsStructural q ↔ LLProvable.isStructFormula q := by
  constructor
  · intro h
    exact isStructFormula_of_ctr_mem_simulationBase (h 0 0).2
  · intro hq L K
    exact ⟨IsSimulationRule.wk L K q .bot hq, IsSimulationRule.ctr L K q .bot hq⟩

/-- Explicit shape characterization of structural atoms in `simulationBase At`: an atom `q` is
structural in `simulationBase At` if and only if `q = !β` or `q = (?β)^\bot` for some `β`. -/
theorem isStructural_simulationBase_iff_shape {At : Type u} (q : Formula At) :
    (simulationBase At).IsStructural q ↔
      (∃ β : Formula At, q = Formula.bang β) ∨
        (∃ β : Formula At, q = (Formula.quest β).perp) :=
  (isStructural_simulationBase_iff q).trans (LLProvable.isStructFormula_iff q)

/-! ### Derived Atomic Rules in Extensions of the Simulation Base -/

section SimExtRules

variable {At : Type u} {B : Base At (Formula At)}

private theorem supports_bot_iff_derives_bot (hUB : (simulationBase At).IsExtension B)
    (L : Multiset (Formula At)) : B.Supports L .bot ↔ B.Derives L .bot := by
  rw [B.supports_bot_iff L, hUB.bot_eq, simulationBase_bot]

private theorem derives_rule0 (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ : Formula At} (hr : IsSimulationRule ⟨[], L, φ⟩) :
    B.Derives L φ :=
  .rule _ (hUB.rules_subset hr) (fun _ hs ↦ nomatch hs)

private theorem derives_rule1 (hUB : (simulationBase At).IsExtension B)
    {s₁ : Sequent (Formula At)} {L : Multiset (Formula At)} {φ : Formula At}
    (hr : IsSimulationRule ⟨[s₁], L, φ⟩)
    (h₁ : B.Derives (s₁.ctx + s₁.discharged) s₁.conclusion) :
    B.Derives L φ := by
  refine .rule _ (hUB.rules_subset hr) ?_
  intro s hs
  simp only [List.mem_singleton] at hs
  exact hs ▸ h₁

private theorem derives_rule2 (hUB : (simulationBase At).IsExtension B)
    {s₁ s₂ : Sequent (Formula At)} {L : Multiset (Formula At)} {φ : Formula At}
    (hr : IsSimulationRule ⟨[s₁, s₂], L, φ⟩)
    (h₁ : B.Derives (s₁.ctx + s₁.discharged) s₁.conclusion)
    (h₂ : B.Derives (s₂.ctx + s₂.discharged) s₂.conclusion) :
    B.Derives L φ := by
  refine .rule _ (hUB.rules_subset hr) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact h₁
  · exact h₂

private theorem derives_rule3 (hUB : (simulationBase At).IsExtension B)
    {s₁ s₂ s₃ : Sequent (Formula At)} {L : Multiset (Formula At)} {φ : Formula At}
    (hr : IsSimulationRule ⟨[s₁, s₂, s₃], L, φ⟩)
    (h₁ : B.Derives (s₁.ctx + s₁.discharged) s₁.conclusion)
    (h₂ : B.Derives (s₂.ctx + s₂.discharged) s₂.conclusion)
    (h₃ : B.Derives (s₃.ctx + s₃.discharged) s₃.conclusion) :
    B.Derives L φ := by
  refine .rule _ (hUB.rules_subset hr) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃

private theorem derives_raa (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ : Formula At}
    (h : B.Derives (L + {φ.perp}) .bot) : B.Derives L φ :=
  derives_rule1 hUB (IsSimulationRule.raa L φ) h

private theorem derives_perpIntro (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ : Formula At}
    (h : B.Derives (L + {φ}) .bot) : B.Derives L φ.perp :=
  derives_rule1 hUB (IsSimulationRule.perpIntro L φ) h

private theorem derives_perpElim (hUB : (simulationBase At).IsExtension B)
    {L K : Multiset (Formula At)} {φ : Formula At}
    (h1 : B.Derives L φ) (h2 : B.Derives K φ.perp) : B.Derives (L + K) .bot :=
  derives_rule2 hUB (IsSimulationRule.perpElim L K φ) (by simpa using h1) (by simpa using h2)

private theorem derives_tensorIntro (hUB : (simulationBase At).IsExtension B)
    {L K : Multiset (Formula At)} {φ ψ : Formula At}
    (h1 : B.Derives L φ) (h2 : B.Derives K ψ) : B.Derives (L + K) (φ.tensor ψ) :=
  derives_rule2 hUB (IsSimulationRule.tensorIntro L K φ ψ) (by simpa using h1) (by simpa using h2)

private theorem derives_tensorElim (hUB : (simulationBase At).IsExtension B)
    {L K : Multiset (Formula At)} {φ ψ χ : Formula At}
    (h1 : B.Derives L (φ.tensor ψ)) (h2 : B.Derives (K + (φ ::ₘ {ψ})) χ) :
    B.Derives (L + K) χ :=
  derives_rule2 hUB (IsSimulationRule.tensorElim L K φ ψ χ) (by simpa using h1) h2

private theorem derives_oneIntro (hUB : (simulationBase At).IsExtension B) :
    B.Derives 0 .one :=
  derives_rule0 hUB IsSimulationRule.oneIntro

private theorem derives_oneElim (hUB : (simulationBase At).IsExtension B)
    {L K : Multiset (Formula At)} {χ : Formula At}
    (h1 : B.Derives L .one) (h2 : B.Derives K χ) : B.Derives (L + K) χ :=
  derives_rule2 hUB (IsSimulationRule.oneElim L K χ) (by simpa using h1) (by simpa using h2)

private theorem derives_parrIntro (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ ψ : Formula At}
    (h : B.Derives (L + (φ.perp ::ₘ {ψ.perp})) .bot) : B.Derives L (φ.parr ψ) :=
  derives_rule1 hUB (IsSimulationRule.parrIntro L φ ψ) h

private theorem derives_parrElim (hUB : (simulationBase At).IsExtension B)
    {L K M : Multiset (Formula At)} {φ ψ χ : Formula At}
    (h1 : B.Derives L (φ.parr ψ)) (h2 : B.Derives (K + {φ}) .bot)
    (h3 : B.Derives (M + {ψ}) χ) : B.Derives (L + K + M) χ :=
  derives_rule3 hUB (IsSimulationRule.parrElim L K M φ ψ χ) (by simpa using h1) h2 h3

private theorem derives_withIntro (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ ψ : Formula At}
    (h1 : B.Derives L φ) (h2 : B.Derives L ψ) : B.Derives L (φ.withOp ψ) :=
  derives_rule2 hUB (IsSimulationRule.withIntro L φ ψ) (by simpa using h1) (by simpa using h2)

private theorem derives_withElimLeft (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ ψ : Formula At}
    (h : B.Derives L (φ.withOp ψ)) : B.Derives L φ :=
  derives_rule1 hUB (IsSimulationRule.withElimLeft L φ ψ) (by simpa using h)

private theorem derives_withElimRight (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ ψ : Formula At}
    (h : B.Derives L (φ.withOp ψ)) : B.Derives L ψ :=
  derives_rule1 hUB (IsSimulationRule.withElimRight L φ ψ) (by simpa using h)

private theorem derives_oplusIntroLeft (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ ψ : Formula At}
    (h : B.Derives L φ) : B.Derives L (φ.oplus ψ) :=
  derives_rule1 hUB (IsSimulationRule.oplusIntroLeft L φ ψ) (by simpa using h)

private theorem derives_oplusIntroRight (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ ψ : Formula At}
    (h : B.Derives L ψ) : B.Derives L (φ.oplus ψ) :=
  derives_rule1 hUB (IsSimulationRule.oplusIntroRight L φ ψ) (by simpa using h)

private theorem derives_oplusElim (hUB : (simulationBase At).IsExtension B)
    {L K : Multiset (Formula At)} {φ ψ χ : Formula At}
    (h1 : B.Derives L (φ.oplus ψ)) (h2 : B.Derives (K + {φ}) χ)
    (h3 : B.Derives (K + {ψ}) χ) : B.Derives (L + K) χ :=
  derives_rule3 hUB (IsSimulationRule.oplusElim L K φ ψ χ) (by simpa using h1) h2 h3

private theorem derives_topIntro (hUB : (simulationBase At).IsExtension B)
    (L : Multiset (Formula At)) : B.Derives L .top :=
  derives_rule0 hUB (IsSimulationRule.topIntro L)

private theorem derives_zeroElim (hUB : (simulationBase At).IsExtension B)
    {L K : Multiset (Formula At)} {χ : Formula At}
    (h : B.Derives L .zero) : B.Derives (L + K) χ :=
  derives_rule1 hUB (IsSimulationRule.zeroElim L K χ) (by simpa using h)

private theorem list_sum_map_singleton (ss : List (Formula At)) :
    (ss.map (fun s ↦ ({s} : Multiset (Formula At)))).sum = Multiset.ofList ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [ih, Multiset.singleton_add]

private theorem mem_zipWith_singleton_ofCtx {ss : List (Formula At)}
    {seq : Sequent (Formula At)}
    (h : seq ∈ List.zipWith Sequent.ofCtx
      (ss.map (fun s ↦ ({s} : Multiset (Formula At)))) ss) :
    ∃ s : Formula At, seq = Sequent.ofCtx {s} s := by
  induction ss with
  | nil => simp at h
  | cons a ss ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, rfl⟩
    · exact ih h

private theorem derives_bangIntro_self (hUB : (simulationBase At).IsExtension B)
    {S : Multiset (Formula At)} {φ : Formula At}
    (hS : B.IsStructuralMultiset S) (h : B.Derives S φ) : B.Derives S φ.bang := by
  induction S using Quotient.inductionOn with
  | h ss =>
    let Ls : List (Multiset (Formula At)) := ss.map (fun s ↦ ({s} : Multiset (Formula At)))
    have hlen : Ls.length = ss.length := List.length_map _
    have hstruct : ∀ s ∈ ss, LLProvable.isStructFormula s := by
      intro s hs
      have hBs : B.IsStructural s := hS s (Multiset.mem_coe.mpr hs)
      exact (isStructural_simulationBase_iff s).mp ((hUB.isStructural_iff s).mp hBs)
    have hsum : Ls.sum = Multiset.ofList ss := list_sum_map_singleton ss
    have hres : B.Derives Ls.sum φ.bang := by
      refine .rule _ (hUB.rules_subset (IsSimulationRule.bangIntro Ls ss φ hlen hstruct)) ?_
      intro seq hseq
      rcases List.mem_append.mp hseq with hzip | hlast
      · rcases mem_zipWith_singleton_ofCtx hzip with ⟨s, rfl⟩
        simpa using Base.Derives.ax (B := B) s
      · simp only [List.mem_singleton] at hlast
        subst hlast
        simpa using h
    rwa [hsum] at hres

private theorem derives_bangElim (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ : Formula At}
    (h : B.Derives L φ.bang) : B.Derives L φ :=
  derives_rule1 hUB (IsSimulationRule.bangElim L φ) (by simpa using h)

private theorem derives_questIntro (hUB : (simulationBase At).IsExtension B)
    {L : Multiset (Formula At)} {φ : Formula At}
    (h : B.Derives L φ) : B.Derives L φ.quest :=
  derives_rule1 hUB (IsSimulationRule.questIntro L φ) (by simpa using h)

private theorem derives_questElim_self_bot (hUB : (simulationBase At).IsExtension B)
    {L S : Multiset (Formula At)} {φ : Formula At}
    (hS : B.IsStructuralMultiset S) (hq : B.Derives L φ.quest)
    (hbody : B.Derives (φ ::ₘ S) .bot) : B.Derives (L + S) .bot := by
  induction S using Quotient.inductionOn with
  | h ss =>
    let Ls : List (Multiset (Formula At)) := ss.map (fun s ↦ ({s} : Multiset (Formula At)))
    have hlen : Ls.length = ss.length := List.length_map _
    have hstruct : ∀ s ∈ ss, LLProvable.isStructFormula s := by
      intro s hs
      have hBs : B.IsStructural s := hS s (Multiset.mem_coe.mpr hs)
      exact (isStructural_simulationBase_iff s).mp ((hUB.isStructural_iff s).mp hBs)
    have hsum : Ls.sum = Multiset.ofList ss := list_sum_map_singleton ss
    have hres : B.Derives (L + Ls.sum) .bot := by
      refine .rule _ (hUB.rules_subset
        (IsSimulationRule.questElim L Ls ss φ .bot hlen hstruct (Or.inl rfl))) ?_
      intro seq hseq
      rcases List.mem_append.mp hseq with hleft | hlast
      · rcases List.mem_append.mp hleft with hqmem | hzip
        · simp only [List.mem_singleton] at hqmem
          subst hqmem
          simpa using hq
        · rcases mem_zipWith_singleton_ofCtx hzip with ⟨s, rfl⟩
          simpa using Base.Derives.ax (B := B) s
      · simp only [List.mem_singleton] at hlast
        subst hlast
        simpa using hbody
    rwa [hsum] at hres

end SimExtRules

/-! ### Completeness Lemma and Completeness Theorem -/

/-- Completeness lemma: for every formula `φ`, every base extension `B` of `simulationBase At`,
and every atomic multiset `L`, support of `(simulationBase At).interpFormula φ` in `B` relative
to `L` is equivalent to atomic derivability `L ⊢_B φ`. -/
theorem supports_iff_derives_of_simulationBase_isExtension {At : Type u} (φ : Formula At) :
    ∀ (B : Base At (Formula At)), (simulationBase At).IsExtension B →
      ∀ (L : Multiset (Formula At)),
        B.Supports L ((simulationBase At).interpFormula φ) ↔ B.Derives L φ := by
  induction φ with
  | atom a =>
    intro B hUB L
    constructor
    · intro h
      have hperp : B.Derives (Formula.atom a ::ₘ {(Formula.atom a).perp}) B.bot := by
        have hd := derives_perpElim hUB (.ax (Formula.atom a)) (.ax (Formula.atom a).perp)
        rw [hUB.bot_eq, simulationBase_bot, ← Multiset.singleton_add]
        exact hd
      have hbot : B.Derives (L + {(Formula.atom a).perp}) .bot := by
        have h' := h B B.isExtension_refl {(Formula.atom a).perp} hperp
        rwa [hUB.bot_eq, simulationBase_bot] at h'
      exact derives_raa hUB hbot
    · intro h
      exact h.supports
  | bot =>
    intro B hUB L
    exact supports_bot_iff_derives_bot hUB L
  | perp α ih =>
    intro B hUB L
    rw [Base.interpFormula_perp, B.supports_perp_iff, B.contextSupports_singleton_iff]
    constructor
    · intro h
      have hα : B.Supports {α} ((simulationBase At).interpFormula α) :=
        (ih B hUB {α}).mpr (.ax α)
      have hbot : B.Derives (L + {α}) .bot :=
        (supports_bot_iff_derives_bot hUB (L + {α})).mp (h B B.isExtension_refl {α} hα)
      exact derives_perpIntro hUB hbot
    · intro hd C hBC K hK
      have hUC := hUB.trans hBC
      have hKα : C.Derives K α := (ih C hUC K).mp hK
      have hbot : C.Derives (K + L) .bot := derives_perpElim hUC hKα (hd.mono hBC)
      rw [add_comm] at hbot
      exact (supports_bot_iff_derives_bot hUC (L + K)).mpr hbot
  | tensor α β ihα ihβ =>
    intro B hUB L
    rw [Base.interpFormula_tensor, B.supports_tensor_iff]
    constructor
    · intro h
      have hctx :
          B.ContextSupports
            ((simulationBase At).interpFormula α ::ₘ {(simulationBase At).interpFormula β})
            {(α.tensor β).perp} .bot := by
        rw [B.contextSupports_pair_iff]
        intro D hBD K₁ K₂ hK₁ hK₂
        have hUD := hUB.trans hBD
        have hd₁ : D.Derives K₁ α := (ihα D hUD K₁).mp hK₁
        have hd₂ : D.Derives K₂ β := (ihβ D hUD K₂).mp hK₂
        have hten : D.Derives (K₁ + K₂) (α.tensor β) := derives_tensorIntro hUD hd₁ hd₂
        have hbot : D.Derives ((K₁ + K₂) + {(α.tensor β).perp}) .bot :=
          derives_perpElim hUD hten (.ax (α.tensor β).perp)
        have heq : {(α.tensor β).perp} + K₁ + K₂ = (K₁ + K₂) + {(α.tensor β).perp} := by ac_rfl
        rw [heq]
        exact (supports_bot_iff_derives_bot hUD _).mpr hbot
      have hbot : B.Derives (L + {(α.tensor β).perp}) .bot :=
        (supports_bot_iff_derives_bot hUB _).mp (h B B.isExtension_refl {(α.tensor β).perp} hctx)
      exact derives_raa hUB hbot
    · intro hd C hBC K hK
      have hUC := hUB.trans hBC
      rw [C.contextSupports_pair_iff] at hK
      have hα : C.Supports {α} ((simulationBase At).interpFormula α) :=
        (ihα C hUC {α}).mpr (.ax α)
      have hβ : C.Supports {β} ((simulationBase At).interpFormula β) :=
        (ihβ C hUC {β}).mpr (.ax β)
      have hKbot : C.Derives (K + (α ::ₘ {β})) .bot := by
        have h' := (supports_bot_iff_derives_bot hUC _).mp
          (hK C C.isExtension_refl {α} {β} hα hβ)
        have heq : K + (α ::ₘ {β}) = K + {α} + {β} := by
          simp only [← Multiset.singleton_add]
          ac_rfl
        rwa [heq]
      exact (supports_bot_iff_derives_bot hUC _).mpr
        (derives_tensorElim hUC (hd.mono hBC) hKbot)
  | one =>
    intro B hUB L
    rw [Base.interpFormula_one, B.supports_one_iff]
    constructor
    · intro h
      have hperp : B.Supports {Formula.one.perp} .bot := by
        have hbot : B.Derives (0 + {Formula.one.perp}) .bot :=
          derives_perpElim hUB (derives_oneIntro hUB) (.ax Formula.one.perp)
        rw [zero_add] at hbot
        exact (supports_bot_iff_derives_bot hUB _).mpr hbot
      have hbot : B.Derives (L + {Formula.one.perp}) .bot :=
        (supports_bot_iff_derives_bot hUB _).mp (h B B.isExtension_refl {Formula.one.perp} hperp)
      exact derives_raa hUB hbot
    · intro hd C hBC K hK
      have hUC := hUB.trans hBC
      have hKd : C.Derives K .bot := (supports_bot_iff_derives_bot hUC K).mp hK
      exact (supports_bot_iff_derives_bot hUC _).mpr (derives_oneElim hUC (hd.mono hBC) hKd)
  | parr α β ihα ihβ =>
    intro B hUB L
    rw [Base.interpFormula_parr, B.supports_parr_iff]
    constructor
    · intro h
      have hαctx :
          B.ContextSupports {(simulationBase At).interpFormula α} {α.perp} .bot := by
        rw [B.contextSupports_singleton_iff]
        intro D hBD N hN
        have hUD := hUB.trans hBD
        have hd : D.Derives N α := (ihα D hUD N).mp hN
        have hbot : D.Derives (N + {α.perp}) .bot := derives_perpElim hUD hd (.ax α.perp)
        rw [add_comm] at hbot
        exact (supports_bot_iff_derives_bot hUD _).mpr hbot
      have hβctx :
          B.ContextSupports {(simulationBase At).interpFormula β} {β.perp} .bot := by
        rw [B.contextSupports_singleton_iff]
        intro D hBD N hN
        have hUD := hUB.trans hBD
        have hd : D.Derives N β := (ihβ D hUD N).mp hN
        have hbot : D.Derives (N + {β.perp}) .bot := derives_perpElim hUD hd (.ax β.perp)
        rw [add_comm] at hbot
        exact (supports_bot_iff_derives_bot hUD _).mpr hbot
      have hbot : B.Derives (L + (α.perp ::ₘ {β.perp})) .bot := by
        have h' := (supports_bot_iff_derives_bot hUB _).mp
          (h B B.isExtension_refl {α.perp} {β.perp} hαctx hβctx)
        have heq : L + (α.perp ::ₘ {β.perp}) = L + {α.perp} + {β.perp} := by
          simp only [← Multiset.singleton_add]
          ac_rfl
        rwa [heq]
      exact derives_parrIntro hUB hbot
    · intro hd C hBC K M hK hM
      have hUC := hUB.trans hBC
      rw [C.contextSupports_singleton_iff] at hK hM
      have hα : C.Supports {α} ((simulationBase At).interpFormula α) :=
        (ihα C hUC {α}).mpr (.ax α)
      have hβ : C.Supports {β} ((simulationBase At).interpFormula β) :=
        (ihβ C hUC {β}).mpr (.ax β)
      have hKd : C.Derives (K + {α}) .bot :=
        (supports_bot_iff_derives_bot hUC _).mp (hK C C.isExtension_refl {α} hα)
      have hMd : C.Derives (M + {β}) .bot :=
        (supports_bot_iff_derives_bot hUC _).mp (hM C C.isExtension_refl {β} hβ)
      exact (supports_bot_iff_derives_bot hUC _).mpr
        (derives_parrElim hUC (hd.mono hBC) hKd hMd)
  | withOp α β ihα ihβ =>
    intro B hUB L
    rw [Base.interpFormula_withOp, B.supports_withOp_iff, ihα B hUB L, ihβ B hUB L]
    constructor
    · rintro ⟨h1, h2⟩
      exact derives_withIntro hUB h1 h2
    · intro hd
      exact ⟨derives_withElimLeft hUB hd, derives_withElimRight hUB hd⟩
  | oplus α β ihα ihβ =>
    intro B hUB L
    rw [Base.interpFormula_oplus, B.supports_oplus_iff]
    constructor
    · intro h
      have hαctx :
          B.ContextSupports {(simulationBase At).interpFormula α} {(α.oplus β).perp} .bot := by
        rw [B.contextSupports_singleton_iff]
        intro D hBD N hN
        have hUD := hUB.trans hBD
        have hd : D.Derives N (α.oplus β) := derives_oplusIntroLeft hUD ((ihα D hUD N).mp hN)
        have hbot : D.Derives (N + {(α.oplus β).perp}) .bot :=
          derives_perpElim hUD hd (.ax (α.oplus β).perp)
        rw [add_comm] at hbot
        exact (supports_bot_iff_derives_bot hUD _).mpr hbot
      have hβctx :
          B.ContextSupports {(simulationBase At).interpFormula β} {(α.oplus β).perp} .bot := by
        rw [B.contextSupports_singleton_iff]
        intro D hBD N hN
        have hUD := hUB.trans hBD
        have hd : D.Derives N (α.oplus β) := derives_oplusIntroRight hUD ((ihβ D hUD N).mp hN)
        have hbot : D.Derives (N + {(α.oplus β).perp}) .bot :=
          derives_perpElim hUD hd (.ax (α.oplus β).perp)
        rw [add_comm] at hbot
        exact (supports_bot_iff_derives_bot hUD _).mpr hbot
      have hbot : B.Derives (L + {(α.oplus β).perp}) .bot :=
        (supports_bot_iff_derives_bot hUB _).mp
          (h B B.isExtension_refl {(α.oplus β).perp} hαctx hβctx)
      exact derives_raa hUB hbot
    · intro hd C hBC K hα hβ
      have hUC := hUB.trans hBC
      rw [C.contextSupports_singleton_iff] at hα hβ
      have hαd : C.Derives (K + {α}) .bot :=
        (supports_bot_iff_derives_bot hUC _).mp
          (hα C C.isExtension_refl {α} ((ihα C hUC {α}).mpr (.ax α)))
      have hβd : C.Derives (K + {β}) .bot :=
        (supports_bot_iff_derives_bot hUC _).mp
          (hβ C C.isExtension_refl {β} ((ihβ C hUC {β}).mpr (.ax β)))
      exact (supports_bot_iff_derives_bot hUC _).mpr
        (derives_oplusElim hUC (hd.mono hBC) hαd hβd)
  | top =>
    intro B hUB L
    rw [Base.interpFormula_top]
    exact ⟨fun _ ↦ derives_topIntro hUB L, fun _ ↦ B.supports_top L⟩
  | zero =>
    intro B hUB L
    rw [Base.interpFormula_zero, B.supports_zero_iff]
    constructor
    · intro h
      have hbot : B.Derives (L + {Formula.zero.perp}) .bot :=
        (supports_bot_iff_derives_bot hUB _).mp (h {Formula.zero.perp})
      exact derives_raa hUB hbot
    · intro hd K
      exact (supports_bot_iff_derives_bot hUB _).mpr (derives_zeroElim hUB hd)
  | bang α ih =>
    intro B hUB L
    rw [Base.interpFormula_bang, B.supports_bang_iff]
    constructor
    · intro h
      have hprem :
          ∀ D : Base At (Formula At), B.IsExtension D →
            ∀ S : Multiset (Formula At), B.IsStructuralMultiset S →
              D.Supports S ((simulationBase At).interpFormula α) →
              D.Supports (S + {α.bang.perp}) .bot := by
        intro D hBD S hSB hSα
        have hUD := hUB.trans hBD
        have hSD : D.IsStructuralMultiset S := (hBD.isStructuralMultiset_iff S).mpr hSB
        have hdα : D.Derives S α := (ih D hUD S).mp hSα
        have hdbang : D.Derives S α.bang := derives_bangIntro_self hUD hSD hdα
        have hbot : D.Derives (S + {α.bang.perp}) .bot :=
          derives_perpElim hUD hdbang (.ax α.bang.perp)
        exact (supports_bot_iff_derives_bot hUD _).mpr hbot
      have hbot : B.Derives (L + {α.bang.perp}) .bot :=
        (supports_bot_iff_derives_bot hUB _).mp (h B B.isExtension_refl {α.bang.perp} hprem)
      exact derives_raa hUB hbot
    · intro hd C hBC K hK
      have hUC := hUB.trans hBC
      have hdα : C.Derives {α.bang} α := derives_bangElim hUC (.ax α.bang)
      have hα : C.Supports {α.bang} ((simulationBase At).interpFormula α) :=
        (ih C hUC {α.bang}).mpr hdα
      have hSbang : B.IsStructuralMultiset {α.bang} := by
        rw [B.isStructuralMultiset_singleton, hUB.isStructural_iff,
          isStructural_simulationBase_iff]
        exact LLProvable.isStructFormula_bang α
      have hbot : C.Derives ({α.bang} + K) .bot :=
        (supports_bot_iff_derives_bot hUC _).mp
          (hK C C.isExtension_refl {α.bang} hSbang hα)
      rw [add_comm] at hbot
      exact (supports_bot_iff_derives_bot hUC _).mpr ((hd.mono hBC).subs hbot)
  | quest α ih =>
    intro B hUB L
    rw [Base.interpFormula_quest, B.supports_quest_iff]
    constructor
    · intro h
      have hSpq : B.IsStructuralMultiset {α.quest.perp} := by
        rw [B.isStructuralMultiset_singleton, hUB.isStructural_iff,
          isStructural_simulationBase_iff]
        exact LLProvable.isStructFormula_perp_quest α
      have hαctx :
          B.ContextSupports {(simulationBase At).interpFormula α} {α.quest.perp} .bot := by
        rw [B.contextSupports_singleton_iff]
        intro D hBD K hK
        have hUD := hUB.trans hBD
        have hdq : D.Derives K α.quest := derives_questIntro hUD ((ih D hUD K).mp hK)
        have hbot : D.Derives (K + {α.quest.perp}) .bot :=
          derives_perpElim hUD hdq (.ax α.quest.perp)
        rw [add_comm] at hbot
        exact (supports_bot_iff_derives_bot hUD _).mpr hbot
      have hbot : B.Derives ({α.quest.perp} + L) .bot :=
        (supports_bot_iff_derives_bot hUB _).mp
          (h B B.isExtension_refl {α.quest.perp} hSpq hαctx)
      rw [add_comm] at hbot
      exact derives_raa hUB hbot
    · intro hd C hBC S hSB hαS
      have hUC := hUB.trans hBC
      rw [C.contextSupports_singleton_iff] at hαS
      have hα : C.Supports {α} ((simulationBase At).interpFormula α) :=
        (ih C hUC {α}).mpr (.ax α)
      have hbody : C.Derives (α ::ₘ S) .bot := by
        have h' := (supports_bot_iff_derives_bot hUC _).mp
          (hαS C C.isExtension_refl {α} hα)
        rwa [add_comm, Multiset.singleton_add] at h'
      have hSC : C.IsStructuralMultiset S := (hBC.isStructuralMultiset_iff S).mpr hSB
      have hbot : C.Derives (L + S) .bot :=
        derives_questElim_self_bot hUC hSC (hd.mono hBC) hbody
      rw [add_comm] at hbot
      exact (supports_bot_iff_derives_bot hUC _).mpr hbot

private theorem supportsMultiset_simulationBase_self {At : Type u}
    (Γ : Multiset (Formula At)) :
    (simulationBase At).SupportsMultiset Γ (Γ.map (simulationBase At).interpFormula) := by
  induction Γ using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero]
    exact .empty
  | cons ψ Γ ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add]
    have hψ : (simulationBase At).Supports {ψ} ((simulationBase At).interpFormula ψ) :=
      (supports_iff_derives_of_simulationBase_isExtension ψ (simulationBase At)
        (Base.isExtension_refl _) {ψ}).mpr (.ax ψ)
    exact .cons hψ ih

/-- Base-extension completeness of Classical Linear Logic: if an inference `Γ ⊩ φ` is universally
valid across all bases, then `Γ ⊢_{LL} φ` is provable in Classical Linear Logic. -/
theorem completeness {At : Type u} {Γ : Multiset (Formula At)} {φ : Formula At}
    (h : IsValidInference Γ φ) : LLProvable Γ φ := by
  have hU :
      (simulationBase At).ContextSupports (Γ.map (simulationBase At).interpFormula) 0
        ((simulationBase At).interpFormula φ) :=
    h (Formula At) (simulationBase At)
  have hsupp : (simulationBase At).Supports Γ ((simulationBase At).interpFormula φ) := by
    have hres :=
      hU (simulationBase At) (Base.isExtension_refl _) Γ (supportsMultiset_simulationBase_self Γ)
    rwa [zero_add] at hres
  have hder : (simulationBase At).Derives Γ φ :=
    (supports_iff_derives_of_simulationBase_isExtension φ (simulationBase At)
      (Base.isExtension_refl _) Γ).mp hsupp
  exact derives_simulationBase_imp_llProvable hder

/-- Soundness and completeness characterization of Classical Linear Logic with respect to
base-extension semantics: `Γ ⊢_{LL} φ ↔ Γ ⊩ φ`. -/
theorem llProvable_iff_isValidInference {At : Type u}
    (Γ : Multiset (Formula At)) (φ : Formula At) :
    LLProvable Γ φ ↔ IsValidInference Γ φ :=
  ⟨soundness, completeness⟩

end Papers.arxiv_2606_13855
