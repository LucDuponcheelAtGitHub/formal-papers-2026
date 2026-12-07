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

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Group.Multiset
public import Papers.arxiv_2606_13855.Completeness
public import Papers.arxiv_2606_13855.PhaseToBaseExamples
import Papers.arxiv_2606_13855.Soundness

/-!
# Counterexamples and Justification of Definitional Repairs

This module formalizes compiling counterexamples on genuine `Base`, `Rule`, and `PhaseModel`
carriers justifying the three documented adjustments relative to the literal text of Ekaterina
Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)*
(`arXiv:2606.13855v2`), proved under standard Lean axioms:

1. **Literal base-extension semantics (`RawIsExtension` + `RawSupports` with `S` structural in
   `B`)**:
   In `arXiv:2606.13855v2`, Definition (Extensions) (lines 347–349) defines `C ⊇ B` without
   requiring structural-atom preservation, while Definition (Support) (lines 423–425) quantifies
   over multisets `S` structural in `B`. On the three-atom base `errataBaseB`
   (`ErrataAtom = {p, q, ⊥}`) and its rule-inclusion extension `errataBaseC`:
   - Monotonicity (Lemma A.1, line 933) fails for `?p` (`raw_monotonicity_counterexample`).
   - Lemma A.2 (line 937) fails for `(!(p^\bot))^\bot` (`raw_notbang_counterexample`).
   - Soundness (Theorem A.10, line 994) fails for `?p ⊢ (!(p^\bot))^\bot`
     (`raw_soundness_counterexample`).

2. **Alternative Variant A (`RawIsExtension` + `VariantASupports` with `S` structural in `C`)**:
   Quantifying over multisets `S` structural in the inner extension `C` breaks formula-to-fact
   intersupport (Lemma 3.8, line 687) for phase models with non-maximal submonoid `J`
   (`variantA_intersupport_counterexample`, `not_variantAIntersupported_quest_factB`).

3. **Literal atomic-rule context-inclusion side condition (`Rule.SatisfiesCtxInclusion`)**:
   In `arXiv:2606.13855v2`, Section 2.3 (line 271) defines a rule to satisfy
   `L_{n+1} ⊆ ⊎_{i=1}^n L_i`, which is violated by the paper's own axiom rule `Ax` (line 293,
   `not_satisfiesCtxInclusion_rule_ax`), the zero-premise rules of the CSL-deadline example
   (Example 2.13, line 368, `cslExampleBase_violates_ctxInclusion`), and the `⊤I` and `0E` rules
   of the simulation base (Definition A.11, line 1030, `simulationBase_violates_ctxInclusion`).

4. **Independence of exponential De Morgan duality (`LLProvableNoDeMorgan`)**:
   Because linear negation `(-)^\bot` is a primitive connective in `Formula` (Section 2.1,
   lines 152–161) while Definition A.11 (line 1031) treats `(?β)^\bot` as structural, omitting
   `LLProvable.perpQuestToBangPerp` renders `{(?φ)^\bot} ⊢ !(φ^\bot)` unprovable
   (`not_llProvableNoDeMorgan_perpQuestToBangPerp`), as witnessed by a two-submonoid phase model
   on `InterSet Bool` (`I_! = {1}`, `I_? = Set.univ`).

## Main declarations

- `Papers.arxiv_2606_13855.RawIsExtension`,
  `Papers.arxiv_2606_13855.RawSupportsBot`,
  `Papers.arxiv_2606_13855.RawSupports`,
  `Papers.arxiv_2606_13855.RawSupportsMultiset`,
  `Papers.arxiv_2606_13855.RawContextSupports`
- `Papers.arxiv_2606_13855.ErrataAtom`,
  `Papers.arxiv_2606_13855.errataBaseB`,
  `Papers.arxiv_2606_13855.errataBaseC`,
  `Papers.arxiv_2606_13855.errataBaseC_derives_inv`,
  `Papers.arxiv_2606_13855.raw_monotonicity_counterexample`,
  `Papers.arxiv_2606_13855.raw_notbang_counterexample`,
  `Papers.arxiv_2606_13855.raw_soundness_counterexample`
- `Papers.arxiv_2606_13855.VariantASupports`,
  `Papers.arxiv_2606_13855.VariantASupportsMultiset`,
  `Papers.arxiv_2606_13855.VariantAContextSupports`,
  `Papers.arxiv_2606_13855.VariantAIntersupported`
- `Papers.arxiv_2606_13855.powersetBoolTrivialJSpace`,
  `Papers.arxiv_2606_13855.powersetBoolTrivialJModel`,
  `Papers.arxiv_2606_13855.variantAFactA`,
  `Papers.arxiv_2606_13855.variantAFactB`,
  `Papers.arxiv_2606_13855.variantABaseC`,
  `Papers.arxiv_2606_13855.variantA_C_le_of_derives`,
  `Papers.arxiv_2606_13855.variantA_intersupport_counterexample`,
  `Papers.arxiv_2606_13855.not_variantAIntersupported_quest_factB`
- `Papers.arxiv_2606_13855.Rule.SatisfiesCtxInclusion`,
  `Papers.arxiv_2606_13855.not_satisfiesCtxInclusion_rule_ax`,
  `Papers.arxiv_2606_13855.cslExampleBase_violates_ctxInclusion`,
  `Papers.arxiv_2606_13855.simulationBase_violates_ctxInclusion`
- `Papers.arxiv_2606_13855.LLProvableNoDeMorgan`,
  `Papers.arxiv_2606_13855.not_llProvableNoDeMorgan_perpQuestToBangPerp`

## Source correspondence

- `arxiv_main.tex` (`arXiv:2606.13855v2`):
  - Section 2.3 (line 271), Definition 2.7 (`Ax`, line 293), Example 2.13 (line 368),
    Definition A.11 (line 1030): `Rule.SatisfiesCtxInclusion`, `not_satisfiesCtxInclusion_rule_ax`,
    `cslExampleBase_violates_ctxInclusion`, `simulationBase_violates_ctxInclusion`
  - Definition 2.11 (Extensions, lines 347–349): `RawIsExtension`
  - Definition 2.14 (Support, lines 401–429): `RawSupports`,
    `RawSupportsMultiset`, `RawContextSupports`
  - Lemma A.1 (line 933): `raw_monotonicity_counterexample`
  - Lemma A.2 (line 937): `raw_notbang_counterexample`
  - Theorem A.10 (line 994): `raw_soundness_counterexample`
  - Lemma 3.8 (line 687): `variantA_intersupport_counterexample`,
    `not_variantAIntersupported_quest_factB`
  - Formula grammar (lines 152–161) and Definition A.11 (line 1031):
    `LLProvableNoDeMorgan`, `not_llProvableNoDeMorgan_perpQuestToBangPerp`
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_13855

universe u v

/-! ### Part 1: Literal Base-Extension Semantics (`RawIsExtension` and `RawSupports`) -/

/-- Unpatched base extension relation requiring rule inclusion, equal falsity atoms, and equal
valuations, without requiring preservation of structural atoms. -/
def RawIsExtension {At : Type u} {Atom : Type v} (B C : Base At Atom) : Prop :=
  B.rules ⊆ C.rules ∧ C.bot = B.bot ∧ C.val = B.val

/-- Reflexivity of `RawIsExtension`. -/
theorem rawIsExtension_refl {At : Type u} {Atom : Type v} (B : Base At Atom) :
    RawIsExtension B B :=
  ⟨Set.Subset.rfl, rfl, rfl⟩

/-- Transitivity of `RawIsExtension`. -/
theorem RawIsExtension.trans {At : Type u} {Atom : Type v} {B C D : Base At Atom}
    (hBC : RawIsExtension B C) (hCD : RawIsExtension C D) : RawIsExtension B D :=
  ⟨Set.Subset.trans hBC.1 hCD.1, hCD.2.1.trans hBC.2.1, hCD.2.2.trans hBC.2.2⟩

/-- Rule-inclusion projection of `RawIsExtension`. -/
theorem RawIsExtension.rules_subset {At : Type u} {Atom : Type v} {B C : Base At Atom}
    (h : RawIsExtension B C) : B.rules ⊆ C.rules := h.1

/-- Falsity-atom equality projection of `RawIsExtension`. -/
theorem RawIsExtension.bot_eq {At : Type u} {Atom : Type v} {B C : Base At Atom}
    (h : RawIsExtension B C) : C.bot = B.bot := h.2.1

/-- Valuation equality projection of `RawIsExtension`. -/
theorem RawIsExtension.val_eq {At : Type u} {Atom : Type v} {B C : Base At Atom}
    (h : RawIsExtension B C) : C.val = B.val := h.2.2

/-- Monotonicity of atomic derivability along `RawIsExtension`. -/
theorem Base.Derives.mono_raw {At : Type u} {Atom : Type v} {B C : Base At Atom}
    (hBC : RawIsExtension B C) {L : Multiset Atom} {p : Atom} (hd : B.Derives L p) :
    C.Derives L p := by
  induction hd with
  | ax p => exact .ax p
  | rule r hr _ ih => exact .rule r (hBC.rules_subset hr) ih

/-- Unpatched atomic-falsity support `⊩_B^L ⊥` quantifying over `RawIsExtension`. -/
def RawSupportsBot {At : Type u} {Atom : Type v} (B : Base At Atom) (L : Multiset Atom) : Prop :=
  ∀ C : Base At Atom, RawIsExtension B C →
    ∀ K : Multiset Atom, C.Derives (C.bot ::ₘ K) C.bot → C.Derives (L + K) C.bot

/-- Unpatched falsity support coincides with atomic derivability `L ⊢_B ⊥`. -/
@[simp, grind =]
theorem rawSupportsBot_iff {At : Type u} {Atom : Type v} (B : Base At Atom) (L : Multiset Atom) :
    RawSupportsBot B L ↔ B.Derives L B.bot := by
  constructor
  · intro h
    simpa using h B (rawIsExtension_refl B) 0 (.ax B.bot)
  · intro h C hBC K hK
    have hL : C.Derives L C.bot := hBC.bot_eq.symm ▸ h.mono_raw hBC
    rw [← Multiset.singleton_add, add_comm {C.bot} K] at hK
    exact hL.subs hK

/-- Unpatched single-formula support relation using `RawIsExtension` everywhere and
`B.IsStructuralMultiset S` in the exponential `(!)` and `(?)` clauses. -/
def RawSupports {At : Type u} {Atom : Type v} (B : Base At Atom) (L : Multiset Atom) :
    Formula Atom → Prop
  | .atom p =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom, C.Derives (p ::ₘ K) C.bot → C.Derives (L + K) C.bot
  | .bot => RawSupportsBot B L
  | .perp φ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom, RawSupports C K φ → RawSupportsBot C (L + K)
  | .tensor φ ψ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ K₁ K₂ : Multiset Atom,
            RawSupports D K₁ φ → RawSupports D K₂ ψ → RawSupportsBot D (K + K₁ + K₂)) →
        RawSupportsBot C (L + K)
  | .one =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom, RawSupportsBot C K → RawSupportsBot C (L + K)
  | .parr φ ψ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K M : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, RawSupports D N φ → RawSupportsBot D (K + N)) →
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, RawSupports D N ψ → RawSupportsBot D (M + N)) →
        RawSupportsBot C (L + K + M)
  | .withOp φ ψ => RawSupports B L φ ∧ RawSupports B L ψ
  | .oplus φ ψ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, RawSupports D N φ → RawSupportsBot D (K + N)) →
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, RawSupports D N ψ → RawSupportsBot D (K + N)) →
        RawSupportsBot C (L + K)
  | .top => True
  | .zero => ∀ K : Multiset Atom, RawSupportsBot B (L + K)
  | .bang φ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ S : Multiset Atom, B.IsStructuralMultiset S →
            RawSupports D S φ → RawSupportsBot D (S + K)) →
        RawSupportsBot C (L + K)
  | .quest φ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ S : Multiset Atom, B.IsStructuralMultiset S →
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, RawSupports D N φ → RawSupportsBot D (S + N)) →
        RawSupportsBot C (S + L)

/-- Atomic derivability implies unpatched atomic support. -/
theorem Base.Derives.rawSupports {At : Type u} {Atom : Type v} {B : Base At Atom}
    {L : Multiset Atom} {p : Atom} (h : B.Derives L p) : RawSupports B L (.atom p) := by
  intro C hBC K hK
  have hL : C.Derives L p := h.mono_raw hBC
  have hK' : C.Derives (K + {p}) C.bot := by
    rw [add_comm, Multiset.singleton_add]
    exact hK
  exact hL.subs hK'

/-- Every atom `p` is supported by `{p}` under `RawSupports`. -/
theorem rawSupports_singleton_atom {At : Type u} {Atom : Type v} (B : Base At Atom) (p : Atom) :
    RawSupports B {p} (.atom p) :=
  (Base.Derives.ax (B := B) p).rawSupports

/-- Unpatched multiset support relation. -/
inductive RawSupportsMultiset {At : Type u} {Atom : Type v} (B : Base At Atom) :
    Multiset Atom → Multiset (Formula Atom) → Prop
  /-- The empty formula multiset is supported by the empty atomic multiset. -/
  | empty : RawSupportsMultiset B 0 0
  /-- Consing a supported formula combines the atomic multisets additively. -/
  | cons {K₁ K₂ : Multiset Atom} {φ : Formula Atom} {Γ : Multiset (Formula Atom)} :
      RawSupports B K₁ φ → RawSupportsMultiset B K₂ Γ →
      RawSupportsMultiset B (K₁ + K₂) (φ ::ₘ Γ)

/-- Unpatched inference support relation `Γ ⊩_B^L φ` quantifying over `RawIsExtension`. -/
def RawContextSupports {At : Type u} {Atom : Type v} (B : Base At Atom)
    (Γ : Multiset (Formula Atom)) (L : Multiset Atom) (φ : Formula Atom) : Prop :=
  ∀ C : Base At Atom, RawIsExtension B C →
    ∀ K : Multiset Atom, RawSupportsMultiset C K Γ → RawSupports C (L + K) φ

/-! ### Three-Atom Counterexample for Literal Semantics -/

/-- Three-atom carrier `{p, q, ⊥}` for the literal base-extension counterexamples. -/
inductive ErrataAtom : Type
  /-- Propositional atom `p`. -/
  | p : ErrataAtom
  /-- Auxiliary atom `q` that becomes structural in the extension. -/
  | q : ErrataAtom
  /-- Designated falsity atom `⊥`. -/
  | bot : ErrataAtom
  deriving DecidableEq

/-- The single non-logical rule of `errataBaseB`: from `∅; p ⊢ ⊥`, conclude `∅ ⊢ ⊥`. -/
def errataRuleP : Rule ErrataAtom :=
  ⟨[⟨0, {.p}, .bot⟩], 0, .bot⟩

/-- Base `B` over `ErrataAtom` generated by `Ax`, `Subs`, and `errataRuleP`. -/
def errataBaseB : Base ErrataAtom ErrataAtom where
  rules :=
    {errataRuleP} ∪
      {r | ∃ a, r = Rule.ax a} ∪
      {r | ∃ K L a b, r = Rule.subs K L a b}
  bot := .bot
  val := id
  ax_mem a := Or.inl (Or.inr ⟨a, rfl⟩)
  subs_mem K L a b := Or.inr ⟨K, L, a, b, rfl⟩

/-- No atom is structural in `errataBaseB`. -/
theorem not_errataBaseB_isStructural (a : ErrataAtom) : ¬ errataBaseB.IsStructural a := by
  intro ha
  have hwk : Rule.wk 0 0 a .bot ∈ errataBaseB.rules := (ha 0 0).1
  rcases hwk with (hr | ⟨x, hx⟩) | ⟨K, L, x, y, hs⟩
  · have hprem := congrArg Rule.premises hr
    simp only [Rule.premises_wk, errataRuleP, List.cons.injEq] at hprem
    cases hprem.2
  · have hprem := congrArg Rule.premises hx
    simp only [Rule.premises_wk, Rule.premises_ax] at hprem
    cases hprem
  · have hprem := congrArg Rule.premises hs
    simp only [Rule.premises_wk, Rule.premises_subs, List.cons.injEq] at hprem
    have hdis := congrArg Sequent.discharged hprem.2.1
    simp only [Sequent.discharged_ofCtx] at hdis
    exact Multiset.singleton_ne_zero x hdis.symm

/-- A multiset is structural in `errataBaseB` if and only if it is empty. -/
@[simp, grind =]
theorem errataBaseB_isStructuralMultiset_iff (S : Multiset ErrataAtom) :
    errataBaseB.IsStructuralMultiset S ↔ S = 0 := by
  constructor
  · intro hS
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩
    exact not_errataBaseB_isStructural a (hS a ha)
  · rintro rfl
    exact errataBaseB.isStructuralMultiset_zero

/-- Zero-premise rule `{p, q} ⊢ ⊥` added in `errataBaseC`. -/
def errataRulePQ : Rule ErrataAtom :=
  ⟨[], {.p, .q}, .bot⟩

/-- Extension `C` of `errataBaseB` adding weakening and contraction for `q` together with
`{p, q} ⊢ ⊥`. -/
def errataBaseC : Base ErrataAtom ErrataAtom where
  rules :=
    errataBaseB.rules ∪
      {errataRulePQ} ∪
      {r | ∃ L K, r = Rule.wk L K .q .bot} ∪
      {r | ∃ L K, r = Rule.ctr L K .q .bot}
  bot := .bot
  val := id
  ax_mem a := Or.inl (Or.inl (Or.inl (errataBaseB.ax_mem a)))
  subs_mem K L a b := Or.inl (Or.inl (Or.inl (errataBaseB.subs_mem K L a b)))

/-- `errataBaseC` is a raw extension of `errataBaseB`. -/
theorem rawIsExtension_errataBaseB_errataBaseC : RawIsExtension errataBaseB errataBaseC :=
  ⟨fun _ hr ↦ Or.inl (Or.inl (Or.inl hr)), rfl, rfl⟩

/-- Atom `q` is structural in `errataBaseC`. -/
theorem errataBaseC_isStructural_q : errataBaseC.IsStructural .q := by
  intro L K
  exact ⟨Or.inl (Or.inr ⟨L, K, rfl⟩), Or.inr ⟨L, K, rfl⟩⟩

/-- Derivability invariant for `errataBaseC`: deriving `⊥` requires either `⊥` or both `p` and
`q` in the context, while deriving any non-`⊥` atom `a` requires `a` in the context. -/
theorem errataBaseC_derives_inv {L : Multiset ErrataAtom} {a : ErrataAtom}
    (h : errataBaseC.Derives L a) :
    if a = .bot then (.p ∈ L ∧ .q ∈ L) ∨ .bot ∈ L else a ∈ L := by
  induction h with
  | ax a =>
    by_cases ha : a = .bot
    · subst ha
      simp
    · simp [ha]
  | rule r hr _ ih =>
    rcases hr with (((hrB | hrPQ) | ⟨K, M, hwk⟩) | ⟨K, M, hctr⟩)
    · rcases hrB with (hrP | ⟨x, hax⟩) | ⟨K, M, x, y, hsub⟩
      · rw [Set.mem_singleton_iff] at hrP
        subst hrP
        have hprem := ih ⟨0, {.p}, .bot⟩ (by simp [errataRuleP])
        simp at hprem
      · subst hax
        by_cases hx : x = .bot
        · subst hx
          simp
        · simp [hx]
      · subst hsub
        have h1 := ih (Sequent.ofCtx K x) (by simp)
        have h2 := ih ⟨M, {x}, y⟩ (by simp)
        simp only [Sequent.ctx_ofCtx, Sequent.discharged_ofCtx, add_zero,
          Sequent.conclusion_ofCtx] at h1
        change if y = .bot then (.p ∈ K + M ∧ .q ∈ K + M) ∨ .bot ∈ K + M else y ∈ K + M
        by_cases hy : y = .bot
        · subst hy
          simp only [↓reduceIte] at h2 ⊢
          by_cases hx : x = .bot
          · subst hx
            simp only [↓reduceIte] at h1
            rcases h1 with ⟨hp, hq⟩ | hbot
            · exact Or.inl ⟨Multiset.mem_add.mpr (Or.inl hp), Multiset.mem_add.mpr (Or.inl hq)⟩
            · exact Or.inr (Multiset.mem_add.mpr (Or.inl hbot))
          · simp only [hx, ↓reduceIte] at h1
            rcases h2 with ⟨hp, hq⟩ | hbot
            · refine Or.inl ⟨?_, ?_⟩
              · rcases Multiset.mem_add.mp hp with hM | hpx
                · exact Multiset.mem_add.mpr (Or.inr hM)
                · rw [Multiset.mem_singleton] at hpx
                  exact Multiset.mem_add.mpr (Or.inl (hpx ▸ h1))
              · rcases Multiset.mem_add.mp hq with hM | hqx
                · exact Multiset.mem_add.mpr (Or.inr hM)
                · rw [Multiset.mem_singleton] at hqx
                  exact Multiset.mem_add.mpr (Or.inl (hqx ▸ h1))
            · rcases Multiset.mem_add.mp hbot with hM | hbx
              · exact Or.inr (Multiset.mem_add.mpr (Or.inr hM))
              · rw [Multiset.mem_singleton] at hbx
                exact False.elim (hx hbx.symm)
        · simp only [hy, ↓reduceIte] at h2 ⊢
          rcases Multiset.mem_add.mp h2 with hM | hyx
          · exact Multiset.mem_add.mpr (Or.inr hM)
          · rw [Multiset.mem_singleton] at hyx
            subst hyx
            simp only [hy, ↓reduceIte] at h1
            exact Multiset.mem_add.mpr (Or.inl h1)
    · rw [Set.mem_singleton_iff] at hrPQ
      subst hrPQ
      simp [errataRulePQ]
    · subst hwk
      have h2 := ih (Sequent.ofCtx M .bot) (by simp)
      simp only [Sequent.ctx_ofCtx, Sequent.discharged_ofCtx, add_zero, Sequent.conclusion_ofCtx,
        ↓reduceIte] at h2
      simp only [Rule.conclusionCtx_wk, Rule.conclusionAtom_wk, ↓reduceIte]
      rcases h2 with ⟨hp, hq⟩ | hbot
      · exact Or.inl ⟨Multiset.mem_add.mpr (Or.inr hp), Multiset.mem_add.mpr (Or.inr hq)⟩
      · exact Or.inr (Multiset.mem_add.mpr (Or.inr hbot))
    · subst hctr
      have h1 := ih (Sequent.ofCtx K .q) (by simp)
      have h2 := ih ⟨M, .q ::ₘ {.q}, .bot⟩ (by simp)
      simp only [Sequent.ctx_ofCtx, Sequent.discharged_ofCtx, add_zero, Sequent.conclusion_ofCtx,
        reduceCtorEq, ↓reduceIte] at h1
      simp only [↓reduceIte] at h2
      simp only [Rule.conclusionCtx_ctr, Rule.conclusionAtom_ctr, ↓reduceIte]
      rcases h2 with ⟨hp, _⟩ | hbot
      · rcases Multiset.mem_add.mp hp with hpM | hpq
        · exact Or.inl ⟨Multiset.mem_add.mpr (Or.inr hpM), Multiset.mem_add.mpr (Or.inl h1)⟩
        · simp at hpq
      · rcases Multiset.mem_add.mp hbot with hbM | hbq
        · exact Or.inr (Multiset.mem_add.mpr (Or.inr hbM))
        · simp at hbq

/-- In `errataBaseC`, `{q} ⊢ ⊥` is not derivable. -/
theorem not_errataBaseC_derives_q_bot : ¬ errataBaseC.Derives {.q} .bot := by
  intro h
  have hinv := errataBaseC_derives_inv h
  simp at hinv

/-- Helper: in any raw extension `D` of `errataBaseC`, `{q}` supports `p^\bot`. -/
private theorem rawSupports_perp_p_of_errataBaseC {D : Base ErrataAtom ErrataAtom}
    (hCD : RawIsExtension errataBaseC D) :
    RawSupports D {.q} (.perp (.atom .p)) := by
  intro E hDE N hN
  have hCE : RawIsExtension errataBaseC E := hCD.trans hDE
  rw [rawSupportsBot_iff]
  have hpq : E.Derives (.p ::ₘ {.q}) E.bot := by
    rw [hCE.bot_eq]
    refine .rule errataRulePQ (hCE.rules_subset (Or.inl (Or.inl (Or.inr rfl)))) ?_
    intro s hs
    cases hs
  have hNq : E.Derives (N + {.q}) E.bot := hN E (rawIsExtension_refl E) {.q} hpq
  rwa [add_comm]

/-- Helper: in `errataBaseB`, the empty context supports `?p` under `RawSupports`. -/
private theorem rawSupports_errataBaseB_quest_p :
    RawSupports errataBaseB 0 (.quest (.atom .p)) := by
  intro C hBC S hS hp
  rw [errataBaseB_isStructuralMultiset_iff] at hS
  subst hS
  have hpC : C.Derives {.p} .bot := by
    have hbot := hp C (rawIsExtension_refl C) {.p} (rawSupports_singleton_atom C .p)
    rw [rawSupportsBot_iff, zero_add, hBC.bot_eq] at hbot
    exact hbot
  rw [rawSupportsBot_iff, zero_add, hBC.bot_eq]
  refine .rule errataRuleP (hBC.rules_subset (Or.inl (Or.inl rfl))) ?_
  intro s hs
  simp only [errataRuleP, List.mem_singleton] at hs
  subst hs
  simpa using hpC

/-- Helper: in `errataBaseB`, the empty context does not support `(!(p^\bot))^\bot` under
`RawSupports`. -/
private theorem not_rawSupports_errataBaseB_perp_bang_perp_p :
    ¬ RawSupports errataBaseB 0 (.perp (.bang (.perp (.atom .p)))) := by
  intro h
  have hbang : RawSupports errataBaseC {.q} (.bang (.perp (.atom .p))) := by
    intro D hCD M hprem
    exact hprem D (rawIsExtension_refl D) {.q}
      (errataBaseC.isStructuralMultiset_singleton.mpr errataBaseC_isStructural_q)
      (rawSupports_perp_p_of_errataBaseC hCD)
  have hbot : RawSupportsBot errataBaseC (0 + {.q}) :=
    h errataBaseC rawIsExtension_errataBaseB_errataBaseC {.q} hbang
  rw [rawSupportsBot_iff, zero_add] at hbot
  exact not_errataBaseC_derives_q_bot hbot

/-- Counterexample to monotonicity under literal base extensions: `errataBaseC` is a raw
extension of `errataBaseB` where `⊩_B^∅ ?p` holds while `⊩_C^∅ ?p` fails. -/
theorem raw_monotonicity_counterexample :
    RawIsExtension errataBaseB errataBaseC ∧
      RawSupports errataBaseB 0 (.quest (.atom .p)) ∧
      ¬ RawSupports errataBaseC 0 (.quest (.atom .p)) := by
  refine ⟨rawIsExtension_errataBaseB_errataBaseC, rawSupports_errataBaseB_quest_p, ?_⟩
  intro hqC
  have hbot : RawSupportsBot errataBaseC ({.q} + 0) :=
    hqC errataBaseC (rawIsExtension_refl errataBaseC) ({.q} : Multiset ErrataAtom)
      (errataBaseC.isStructuralMultiset_singleton.mpr errataBaseC_isStructural_q)
      (fun D hCD N hN ↦
        rawSupports_perp_p_of_errataBaseC (rawIsExtension_refl errataBaseC) D hCD N hN)
  rw [rawSupportsBot_iff, add_zero] at hbot
  exact not_errataBaseC_derives_q_bot hbot

/-- Counterexample to the negated-bang characterization under literal base extensions: the
right-hand quantification over `S` structural in `errataBaseB` holds for `φ = p^\bot` and
`L = ∅`, yet `⊩_B^∅ (!(p^\bot))^\bot` fails. -/
theorem raw_notbang_counterexample :
    (∀ C, RawIsExtension errataBaseB C →
      ∀ S, errataBaseB.IsStructuralMultiset S →
        RawSupports C S (.perp (.atom .p)) → C.Derives (S + 0) C.bot) ∧
      ¬ RawSupports errataBaseB 0 (.perp (.bang (.perp (.atom .p)))) := by
  refine ⟨?_, not_rawSupports_errataBaseB_perp_bang_perp_p⟩
  intro C hBC S hS hp
  rw [errataBaseB_isStructuralMultiset_iff] at hS
  subst hS
  have hpC : C.Derives {.p} .bot := by
    have hbot := hp C (rawIsExtension_refl C) {.p} (rawSupports_singleton_atom C .p)
    rw [rawSupportsBot_iff, zero_add, hBC.bot_eq] at hbot
    exact hbot
  rw [zero_add, hBC.bot_eq]
  refine .rule errataRuleP (hBC.rules_subset (Or.inl (Or.inl rfl))) ?_
  intro s hs
  simp only [errataRuleP, List.mem_singleton] at hs
  subst hs
  simpa using hpC

/-- Counterexample to soundness under literal base extensions: `?p ⊢_{LL} (!(p^\bot))^\bot` is
provable in Classical Linear Logic, yet `errataBaseB` does not support the inference under
`RawContextSupports`. -/
theorem raw_soundness_counterexample :
    LLProvable {Formula.quest (.atom ErrataAtom.p)}
      ((Formula.atom ErrataAtom.p).perp.bang.perp) ∧
      ¬ RawContextSupports errataBaseB {Formula.quest (.atom ErrataAtom.p)} 0
        ((Formula.atom ErrataAtom.p).perp.bang.perp) := by
  refine ⟨LLProvable.quest_perp_bang_perp (.atom ErrataAtom.p), ?_⟩
  intro hcs
  have hsup : RawSupports errataBaseB (0 + 0) ((Formula.atom ErrataAtom.p).perp.bang.perp) :=
    hcs errataBaseB (rawIsExtension_refl errataBaseB) 0
      (RawSupportsMultiset.cons rawSupports_errataBaseB_quest_p .empty)
  rw [zero_add] at hsup
  exact not_rawSupports_errataBaseB_perp_bang_perp_p hsup

/-! ### Part 2: Alternative Variant A (`S` Structural in Inner Extension `C`) -/

/-- Variant A support relation: identical to `RawSupports` except that the `(!)` and `(?)`
clauses require `S` to be structural in the inner extension `C` rather than the outer base `B`. -/
def VariantASupports {At : Type u} {Atom : Type v} (B : Base At Atom) (L : Multiset Atom) :
    Formula Atom → Prop
  | .atom p =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom, C.Derives (p ::ₘ K) C.bot → C.Derives (L + K) C.bot
  | .bot => RawSupportsBot B L
  | .perp φ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom, VariantASupports C K φ → RawSupportsBot C (L + K)
  | .tensor φ ψ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ K₁ K₂ : Multiset Atom,
            VariantASupports D K₁ φ → VariantASupports D K₂ ψ →
              RawSupportsBot D (K + K₁ + K₂)) →
        RawSupportsBot C (L + K)
  | .one =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom, RawSupportsBot C K → RawSupportsBot C (L + K)
  | .parr φ ψ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K M : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, VariantASupports D N φ → RawSupportsBot D (K + N)) →
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, VariantASupports D N ψ → RawSupportsBot D (M + N)) →
        RawSupportsBot C (L + K + M)
  | .withOp φ ψ => VariantASupports B L φ ∧ VariantASupports B L ψ
  | .oplus φ ψ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, VariantASupports D N φ → RawSupportsBot D (K + N)) →
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, VariantASupports D N ψ → RawSupportsBot D (K + N)) →
        RawSupportsBot C (L + K)
  | .top => True
  | .zero => ∀ K : Multiset Atom, RawSupportsBot B (L + K)
  | .bang φ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ S : Multiset Atom, C.IsStructuralMultiset S →
            VariantASupports D S φ → RawSupportsBot D (S + K)) →
        RawSupportsBot C (L + K)
  | .quest φ =>
    ∀ C : Base At Atom, RawIsExtension B C →
      ∀ S : Multiset Atom, C.IsStructuralMultiset S →
        (∀ D : Base At Atom, RawIsExtension C D →
          ∀ N : Multiset Atom, VariantASupports D N φ → RawSupportsBot D (S + N)) →
        RawSupportsBot C (S + L)

/-- Atomic derivability implies Variant A atomic support. -/
theorem Base.Derives.variantASupports {At : Type u} {Atom : Type v} {B : Base At Atom}
    {L : Multiset Atom} {p : Atom} (h : B.Derives L p) : VariantASupports B L (.atom p) :=
  h.rawSupports

/-- Multiset support under Variant A. -/
inductive VariantASupportsMultiset {At : Type u} {Atom : Type v} (B : Base At Atom) :
    Multiset Atom → Multiset (Formula Atom) → Prop
  /-- The empty formula multiset is supported by the empty atomic multiset. -/
  | empty : VariantASupportsMultiset B 0 0
  /-- Consing a supported formula combines the atomic multisets additively. -/
  | cons {K₁ K₂ : Multiset Atom} {φ : Formula Atom} {Γ : Multiset (Formula Atom)} :
      VariantASupports B K₁ φ → VariantASupportsMultiset B K₂ Γ →
      VariantASupportsMultiset B (K₁ + K₂) (φ ::ₘ Γ)

/-- Inference support under Variant A. -/
def VariantAContextSupports {At : Type u} {Atom : Type v} (B : Base At Atom)
    (Γ : Multiset (Formula Atom)) (L : Multiset Atom) (φ : Formula Atom) : Prop :=
  ∀ C : Base At Atom, RawIsExtension B C →
    ∀ K : Multiset Atom, VariantASupportsMultiset C K Γ → VariantASupports C (L + K) φ

/-- Mutual intersupport of two formulas under Variant A. -/
def VariantAIntersupported {At : Type u} {Atom : Type v} (B : Base At Atom)
    (φ ψ : Formula Atom) : Prop :=
  VariantAContextSupports B {φ} 0 ψ ∧ VariantAContextSupports B {ψ} 0 φ

/-! ### Non-Maximal `J` Phase-Model Counterexample for Variant A -/

/-- Phase space `(𝒫({false, true}), ∩, {false, true})` with pole `⊥ = {∅}` and trivial
submonoid `J = ⊥` (strictly smaller than the maximal idempotent submonoid `⊤`). -/
def powersetBoolTrivialJSpace : PhaseSpace (InterSet Bool) where
  botSet := powersetBoolBot
  J := ⊥
  weak_idempotent := by
    intro j hj
    rw [Submonoid.mem_bot] at hj
    subst hj
    simp

/-- `{∅, {false}}` is a fact in `powersetBoolTrivialJSpace`. -/
theorem isFact_powersetBoolTrivialJ_factA :
    powersetBoolTrivialJSpace.IsFact powersetBoolFactA := by
  rw [PhaseSpace.isFact_iff, PhaseSpace.biorth_def]
  change phaseOrth powersetBoolBot (phaseOrth powersetBoolBot powersetBoolFactA) =
    powersetBoolFactA
  rw [phaseOrth_powersetBool_factA, phaseOrth_powersetBool_factB]

/-- Phase model over `Unit` on `powersetBoolTrivialJSpace` sending `()` to `{∅, {false}}`. -/
def powersetBoolTrivialJModel : PhaseModel Unit (InterSet Bool) where
  toPhaseSpace := powersetBoolTrivialJSpace
  val _ := ⟨powersetBoolFactA, isFact_powersetBoolTrivialJ_factA⟩

/-- The definable fact `{∅, {false}}` in `powersetBoolTrivialJModel`. -/
def variantAFactA : powersetBoolTrivialJModel.DefinableFact :=
  PhaseModel.DefinableFact.ofAtom powersetBoolTrivialJModel ()

/-- The definable fact `{∅, {true}} = ({∅, {false}})^\bot` in `powersetBoolTrivialJModel`. -/
def variantAFactB : powersetBoolTrivialJModel.DefinableFact :=
  variantAFactA.perp

/-- In `powersetBoolTrivialJModel`, `⟦?f_B⟧ = ⊤` (carrier `Set.univ`) because `f_B^\bot = f_A`
is disjoint from `I = {1}`. -/
theorem evalBaseFormula_quest_variantAFactB :
    powersetBoolTrivialJModel.evalBaseFormula (.quest (.atom variantAFactB)) =
      PhaseModel.DefinableFact.top powersetBoolTrivialJModel := by
  apply Subtype.ext
  apply SetLike.ext'
  change phaseOrth powersetBoolBot
      (phaseOrth powersetBoolBot (phaseOrth powersetBoolBot powersetBoolFactA) ∩
        powersetBoolTrivialJSpace.I) =
    Set.univ
  rw [phaseOrth_powersetBool_factA, phaseOrth_powersetBool_factB]
  have hinter : powersetBoolFactA ∩ powersetBoolTrivialJSpace.I = ∅ := by
    ext ⟨s⟩
    change (⟨s⟩ : InterSet Bool) ∈ ({⟨∅⟩, ⟨{false}⟩} : Set (InterSet Bool)) ∧
        (⟨s⟩ : InterSet Bool) ∈ powersetBoolTrivialJSpace.I ↔ False
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, PhaseSpace.I_def, Set.mem_inter_iff,
      iff_false, not_and]
    rintro (h | h) _ hJ
    · have hs1 : s = Set.univ := congrArg InterSet.set (Submonoid.mem_bot.mp hJ)
      have hs0 : s = ∅ := congrArg InterSet.set h
      exact (hs0 ▸ hs1 ▸ Set.mem_univ true : true ∈ (∅ : Set Bool))
    · have hs1 : s = Set.univ := congrArg InterSet.set (Submonoid.mem_bot.mp hJ)
      have hsf : s = {false} := congrArg InterSet.set h
      have hts : true ∈ ({false} : Set Bool) := hsf ▸ hs1 ▸ Set.mem_univ true
      simp at hts
  rw [hinter]
  exact powersetBoolTrivialJSpace.orth_empty

/-- Extension of `powersetBoolTrivialJModel.toBase` that adds weakening and contraction rules
for `variantAFactA`. -/
def variantABaseC : Base Unit powersetBoolTrivialJModel.DefinableFact where
  rules :=
    powersetBoolTrivialJModel.toBase.rules ∪
      {r | ∃ L K, r = Rule.wk L K variantAFactA powersetBoolTrivialJModel.toBase.bot} ∪
      {r | ∃ L K, r = Rule.ctr L K variantAFactA powersetBoolTrivialJModel.toBase.bot}
  bot := powersetBoolTrivialJModel.toBase.bot
  val := powersetBoolTrivialJModel.toBase.val
  ax_mem p := Or.inl (Or.inl (powersetBoolTrivialJModel.toBase.ax_mem p))
  subs_mem K L p r := Or.inl (Or.inl (powersetBoolTrivialJModel.toBase.subs_mem K L p r))

/-- `variantABaseC` is a raw extension of `powersetBoolTrivialJModel.toBase`. -/
theorem rawIsExtension_toBase_variantABaseC :
    RawIsExtension powersetBoolTrivialJModel.toBase variantABaseC :=
  ⟨fun _ hr ↦ Or.inl (Or.inl hr), rfl, rfl⟩

/-- `variantAFactA` is structural in `variantABaseC`. -/
theorem variantABaseC_isStructural_factA : variantABaseC.IsStructural variantAFactA := by
  intro L K
  exact ⟨Or.inl (Or.inr ⟨L, K, rfl⟩), Or.inr ⟨L, K, rfl⟩⟩

/-- Helper mirroring multiset-product soundness for zipped tensor-rule premises. -/
private theorem prod_zipWith_le_of_forall {At : Type u} {M : Type v} [CommMonoid M]
    (P : PhaseModel At M) {Ls : List (Multiset P.DefinableFact)} {as : List P.DefinableFact}
    (hlen : Ls.length = as.length)
    (h : ∀ s ∈ List.zipWith Sequent.ofCtx Ls as,
      ((s.ctx + s.discharged).prod : Set M) ⊆ (s.conclusion : Set M)) :
    ((Ls.sum.prod : P.DefinableFact) : Set M) ⊆ (as.prod : Set M) := by
  induction Ls generalizing as with
  | nil =>
    cases as with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons L Ls ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp,
        Sequent.ctx_ofCtx, Sequent.discharged_ofCtx, add_zero,
        Sequent.conclusion_ofCtx] at h
      rw [List.sum_cons, List.prod_cons, Multiset.prod_add]
      exact PhaseSpace.Fact.tensor_mono h.1 (ih hlen h.2)

/-- One-step inclusion soundness for every rule in `P.toBase`. -/
private theorem le_of_isPhaseToBaseRule {At : Type u} {M : Type v} [CommMonoid M]
    (P : PhaseModel At M) {r : Rule P.DefinableFact} (hr : P.IsPhaseToBaseRule r)
    (ih : ∀ s ∈ r.premises,
      ((s.ctx + s.discharged).prod : Set M) ⊆ (s.conclusion : Set M)) :
    ((r.conclusionCtx.prod : P.DefinableFact) : Set M) ⊆ (r.conclusionAtom : Set M) := by
  rcases hr with ⟨p⟩ | ⟨K, L, q, p⟩ | ⟨K, p⟩ |
    ⟨Ls, as, K, bs, hlen, _, _, hsub⟩ |
    ⟨K, as, L, b, _, hsub⟩ |
    ⟨K, L, a⟩ | ⟨S, a, hS⟩
  · simp
  · have hK : (K.prod : Set M) ⊆ (q : Set M) := by
      simpa using ih (Sequent.ofCtx K q) (by simp)
    have hLq : ((L + {q}).prod : Set M) ⊆ (p : Set M) := by
      simpa using ih ⟨L, {q}, p⟩ (by simp)
    rw [Multiset.prod_add, Multiset.prod_singleton] at hLq
    change ((K + L).prod : Set M) ⊆ (p : Set M)
    rw [Multiset.prod_add, mul_comm]
    exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono Set.Subset.rfl hK) hLq
  · have hKp : ((K + {p.perp}).prod : Set M) ⊆ (PhaseModel.DefinableFact.bot P : Set M) := by
      simpa using ih ⟨K, {p.perp}, PhaseModel.DefinableFact.bot P⟩ (by simp)
    rw [Multiset.prod_add, Multiset.prod_singleton] at hKp
    exact (PhaseSpace.Fact.le_iff_tensor_perp_le_bot (X := K.prod.1) (Y := p.1)).mpr hKp
  · have hLs : ((Ls.sum.prod : P.DefinableFact) : Set M) ⊆ (as.prod : Set M) :=
      prod_zipWith_le_of_forall P hlen (fun s hs ↦ ih s (List.mem_append_left _ hs))
    have hKbs : (((K + Multiset.ofList bs).prod : P.DefinableFact) : Set M) ⊆
        (PhaseModel.DefinableFact.bot P : Set M) :=
      ih ⟨K, Multiset.ofList bs, PhaseModel.DefinableFact.bot P⟩ (by simp)
    rw [Multiset.prod_add, Multiset.prod_coe] at hKbs
    change (((Ls.sum + K).prod : P.DefinableFact) : Set M) ⊆
      (PhaseModel.DefinableFact.bot P : Set M)
    rw [Multiset.prod_add, mul_comm]
    exact Set.Subset.trans
      (PhaseSpace.Fact.tensor_mono Set.Subset.rfl (Set.Subset.trans hLs hsub)) hKbs
  · have hKa : (K.prod : Set M) ⊆ ⋂ a ∈ as, (a : Set M) := by
      rw [Set.subset_iInter₂_iff]
      intro a ha
      have hmem : Sequent.ofCtx K a ∈ (P.interRule K as L b).premises :=
        List.mem_append_left _ (List.mem_map_of_mem ha)
      simpa using ih (Sequent.ofCtx K a) hmem
    have hKb : (K.prod : Set M) ⊆ (b : Set M) := Set.Subset.trans hKa hsub
    have hLb : (((L + {b}).prod : P.DefinableFact) : Set M) ⊆
        (PhaseModel.DefinableFact.bot P : Set M) :=
      ih ⟨L, {b}, PhaseModel.DefinableFact.bot P⟩ (by simp)
    rw [Multiset.prod_add, Multiset.prod_singleton] at hLb
    change (((K + L).prod : P.DefinableFact) : Set M) ⊆ (PhaseModel.DefinableFact.bot P : Set M)
    rw [Multiset.prod_add, mul_comm]
    exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono Set.Subset.rfl hKb) hLb
  · have hK : (K.prod : Set M) ⊆ (a.bang : Set M) := by
      simpa using ih (Sequent.ofCtx K a.bang) (by simp)
    have hL : (L.prod : Set M) ⊆ (PhaseModel.DefinableFact.bot P : Set M) := by
      simpa using ih (Sequent.ofCtx L (PhaseModel.DefinableFact.bot P)) (by simp)
    change (((K + L).prod : P.DefinableFact) : Set M) ⊆ (PhaseModel.DefinableFact.bot P : Set M)
    rw [Multiset.prod_add]
    calc
      ((K.prod * L.prod : P.DefinableFact) : Set M) ⊆
          ((a.bang * PhaseModel.DefinableFact.bot P : P.DefinableFact) : Set M) :=
        PhaseSpace.Fact.tensor_mono hK hL
      _ ⊆ (PhaseModel.DefinableFact.bot P : Set M) :=
        a.1.bang_tensor_le (PhaseSpace.Fact.bot P.toPhaseSpace)
  · have hSa : (S.prod : Set M) ⊆ (a : Set M) := by
      simpa using ih (Sequent.ofCtx S a) (by simp)
    have hS' : ∀ s ∈ S.map Subtype.val, ∃ m : P.toPhaseSpace.Fact, s = m.bang := by
      intro s hs
      rcases Multiset.mem_map.mp hs with ⟨t, ht, rfl⟩
      rcases hS t ht with ⟨m, rfl⟩
      exact ⟨m.1, rfl⟩
    have hSa' : (((S.map Subtype.val).prod : P.toPhaseSpace.Fact) : Set M) ⊆ a.1 := by
      rwa [← PhaseModel.DefinableFact.val_prod]
    have hbang := PhaseSpace.Fact.multiset_prod_le_bang hS' hSa'
    rwa [← PhaseModel.DefinableFact.val_prod] at hbang

/-- Soundness of atomic derivability in `variantABaseC` with respect to fact inclusion in
`powersetBoolTrivialJModel`: both weakening and contraction for `variantAFactA` preserve
inclusion because `1 = Set.univ` and every element of `InterSet Bool` is idempotent. -/
theorem variantA_C_le_of_derives {L : Multiset powersetBoolTrivialJModel.DefinableFact}
    {d : powersetBoolTrivialJModel.DefinableFact} (h : variantABaseC.Derives L d) :
    (powersetBoolTrivialJModel.evalMultiset L : Set (InterSet Bool)) ⊆
      (d : Set (InterSet Bool)) := by
  rw [PhaseModel.evalMultiset_def]
  induction h with
  | ax p =>
    simp
  | rule r hr _ ih =>
    rcases hr with (hrB | ⟨K, M, hwk⟩) | ⟨K, M, hctr⟩
    · exact le_of_isPhaseToBaseRule powersetBoolTrivialJModel hrB ih
    · subst hwk
      have hM : (M.prod : Set (InterSet Bool)) ⊆
          (PhaseModel.DefinableFact.bot powersetBoolTrivialJModel : Set (InterSet Bool)) := by
        simpa using ih (Sequent.ofCtx M powersetBoolTrivialJModel.toBase.bot) (by simp)
      have hone :
          (PhaseModel.DefinableFact.one powersetBoolTrivialJModel : Set (InterSet Bool)) =
            Set.univ :=
        phaseOrth_powersetBool_bot
      have hK1 : (K.prod : Set (InterSet Bool)) ⊆
          (PhaseModel.DefinableFact.one powersetBoolTrivialJModel : Set (InterSet Bool)) := by
        rw [hone]
        exact Set.subset_univ _
      change (((K + M).prod : powersetBoolTrivialJModel.DefinableFact) : Set (InterSet Bool)) ⊆
        (PhaseModel.DefinableFact.bot powersetBoolTrivialJModel : Set (InterSet Bool))
      rw [Multiset.prod_add]
      calc
        ((K.prod * M.prod : powersetBoolTrivialJModel.DefinableFact) : Set (InterSet Bool)) ⊆
            ((PhaseModel.DefinableFact.one powersetBoolTrivialJModel *
              PhaseModel.DefinableFact.bot powersetBoolTrivialJModel :
                powersetBoolTrivialJModel.DefinableFact) : Set (InterSet Bool)) :=
          PhaseSpace.Fact.tensor_mono hK1 hM
        _ = (PhaseModel.DefinableFact.bot powersetBoolTrivialJModel : Set (InterSet Bool)) := by
          simp
    · subst hctr
      have hK : (K.prod : Set (InterSet Bool)) ⊆ (variantAFactA : Set (InterSet Bool)) := by
        simpa using ih (Sequent.ofCtx K variantAFactA) (by simp)
      have hM : ((M + (variantAFactA ::ₘ {variantAFactA})).prod : Set (InterSet Bool)) ⊆
          (PhaseModel.DefinableFact.bot powersetBoolTrivialJModel : Set (InterSet Bool)) := by
        simpa using ih
          ⟨M, variantAFactA ::ₘ {variantAFactA}, powersetBoolTrivialJModel.toBase.bot⟩ (by simp)
      have hdup : (variantAFactA : Set (InterSet Bool)) ⊆
          ((variantAFactA.tensor variantAFactA : powersetBoolTrivialJModel.DefinableFact) :
            Set (InterSet Bool)) := by
        intro x hx
        apply powersetBoolTrivialJSpace.subset_biorth
        exact ⟨x, hx, x, hx, InterSet.ext (Set.inter_self x.set)⟩
      rw [Multiset.prod_add, Multiset.prod_cons, Multiset.prod_singleton] at hM
      change (((K + M).prod : powersetBoolTrivialJModel.DefinableFact) : Set (InterSet Bool)) ⊆
        (PhaseModel.DefinableFact.bot powersetBoolTrivialJModel : Set (InterSet Bool))
      rw [Multiset.prod_add, mul_comm]
      exact Set.Subset.trans
        (PhaseSpace.Fact.tensor_mono Set.Subset.rfl (Set.Subset.trans hK hdup)) hM

/-- In `variantABaseC`, `{variantAFactA} ⊢ ⊥` is not derivable. -/
theorem not_variantABaseC_derives_factA_bot :
    ¬ variantABaseC.Derives {variantAFactA} powersetBoolTrivialJModel.toBase.bot := by
  intro h
  have hsub := variantA_C_le_of_derives h
  rw [PhaseModel.evalMultiset_singleton] at hsub
  have hmem : (⟨{false}⟩ : InterSet Bool) ∈
      (powersetBoolTrivialJModel.toBase.bot : Set (InterSet Bool)) :=
    hsub (Or.inr rfl)
  change (⟨{false}⟩ : InterSet Bool) ∈ ({⟨∅⟩} : Set (InterSet Bool)) at hmem
  rw [Set.mem_singleton_iff, InterSet.ext_iff] at hmem
  change ({false} : Set Bool) = ∅ at hmem
  exact (hmem ▸ Set.mem_singleton false : false ∈ (∅ : Set Bool))

/-- Counterexample to formula-to-fact intersupport under Variant A: in
`powersetBoolTrivialJModel.toBase`, the empty context supports `⟦?f_B⟧` yet does not support
`?f_B`. -/
theorem variantA_intersupport_counterexample :
    VariantASupports powersetBoolTrivialJModel.toBase 0
      (.atom (powersetBoolTrivialJModel.evalBaseFormula (.quest (.atom variantAFactB)))) ∧
      ¬ VariantASupports powersetBoolTrivialJModel.toBase 0 (.quest (.atom variantAFactB)) := by
  constructor
  · apply Base.Derives.variantASupports
    apply powersetBoolTrivialJModel.derives_toBase_of_le
    rw [evalBaseFormula_quest_variantAFactB]
    exact Set.subset_univ _
  · intro hq
    have hprem :
        ∀ D : Base Unit powersetBoolTrivialJModel.DefinableFact,
          RawIsExtension variantABaseC D →
          ∀ N : Multiset powersetBoolTrivialJModel.DefinableFact,
            VariantASupports D N (.atom variantAFactB) →
              RawSupportsBot D ({variantAFactA} + N) := by
      intro D hCD N hN
      have hBD : RawIsExtension powersetBoolTrivialJModel.toBase D :=
        rawIsExtension_toBase_variantABaseC.trans hCD
      rw [rawSupportsBot_iff]
      have hpair : D.Derives (variantAFactB ::ₘ {variantAFactA}) D.bot := by
        rw [hBD.bot_eq]
        have hbase :=
          (powersetBoolTrivialJModel.derives_toBase_pair_perp_bot variantAFactA).mono_raw hBD
        have heq :
            ({variantAFactA} + {variantAFactA.perp} :
              Multiset powersetBoolTrivialJModel.DefinableFact) =
              variantAFactB ::ₘ {variantAFactA} := by
          rw [add_comm, Multiset.singleton_add]
          rfl
        rwa [heq] at hbase
      have hND : D.Derives (N + {variantAFactA}) D.bot :=
        hN D (rawIsExtension_refl D) {variantAFactA} hpair
      rwa [add_comm]
    have hbot : RawSupportsBot variantABaseC ({variantAFactA} + 0) :=
      hq variantABaseC rawIsExtension_toBase_variantABaseC {variantAFactA}
        (variantABaseC.isStructuralMultiset_singleton.mpr variantABaseC_isStructural_factA)
        hprem
    rw [rawSupportsBot_iff, add_zero] at hbot
    exact not_variantABaseC_derives_factA_bot hbot

/-- Under Variant A, `?f_B` and `⟦?f_B⟧` fail to be intersupported in
`powersetBoolTrivialJModel.toBase`. -/
theorem not_variantAIntersupported_quest_factB :
    ¬ VariantAIntersupported powersetBoolTrivialJModel.toBase
      (.quest (.atom variantAFactB))
      (.atom (powersetBoolTrivialJModel.evalBaseFormula (.quest (.atom variantAFactB)))) := by
  intro hinter
  have hsup : VariantASupports powersetBoolTrivialJModel.toBase (0 + 0)
      (.quest (.atom variantAFactB)) :=
    hinter.2 powersetBoolTrivialJModel.toBase
      (rawIsExtension_refl powersetBoolTrivialJModel.toBase) 0
      (VariantASupportsMultiset.cons variantA_intersupport_counterexample.1 .empty)
  rw [zero_add] at hsup
  exact variantA_intersupport_counterexample.2 hsup

/-! ### Part 3: Context-Inclusion Side Condition on Atomic Rules -/

/-- Literal context-inclusion side condition `L_{n+1} ⊆ ⊎_{i=1}^n L_i` stated for atomic rules
in `arXiv:2606.13855v2` (Section 2.3, line 271). -/
def Rule.SatisfiesCtxInclusion {Atom : Type v} (r : Rule Atom) : Prop :=
  r.conclusionCtx ≤ (r.premises.map Sequent.ctx).sum

/-- Every axiom rule `Ax` (`p ⊢ p`, line 293) violates `Rule.SatisfiesCtxInclusion` because it has
zero premises (`n = 0`) and non-empty conclusion context `{p}`. -/
theorem not_satisfiesCtxInclusion_rule_ax {Atom : Type v} (p : Atom) :
    ¬ (Rule.ax p).SatisfiesCtxInclusion := by
  intro h
  simp [Rule.SatisfiesCtxInclusion] at h

/-- The first two zero-premise custom rules `⊢ (p ⊢ q)` and `⊢ (q ⊢ r)` of the paper's
CSL-deadline example (`Example 2.13`, line 368; `cslExampleBase`) violate
`Rule.SatisfiesCtxInclusion`. -/
theorem cslExampleBase_violates_ctxInclusion :
    ∃ r ∈ cslExampleBase.rules, ¬ r.SatisfiesCtxInclusion := by
  refine ⟨⟨[], {CslAtom.p}, CslAtom.q⟩, Or.inl (Or.inl (Or.inl rfl)), ?_⟩
  intro h
  simp [Rule.SatisfiesCtxInclusion] at h

/-- The simulation base `simulationBase` (Definition A.11, line 1030) contains rules violating
`Rule.SatisfiesCtxInclusion`, including `⊤I` (`L ⊢ ⊤` for non-empty `L`) and `0E`
(`L ⊢ 0 ⟹ L, K ⊢ χ` for non-empty `K`). -/
theorem simulationBase_violates_ctxInclusion (a : Unit) :
    (∃ r ∈ (simulationBase Unit).rules,
      r = ⟨[], {Formula.atom a}, .top⟩ ∧ ¬ r.SatisfiesCtxInclusion) ∧
    (∃ r ∈ (simulationBase Unit).rules,
      r = ⟨[Sequent.ofCtx 0 .zero], {Formula.atom a}, .bot⟩ ∧
        ¬ r.SatisfiesCtxInclusion) := by
  refine ⟨⟨⟨[], {Formula.atom a}, .top⟩, IsSimulationRule.topIntro {Formula.atom a}, rfl, ?_⟩,
    ⟨⟨[Sequent.ofCtx 0 .zero], {Formula.atom a}, .bot⟩,
      IsSimulationRule.zeroElim 0 {Formula.atom a} .bot, rfl, ?_⟩⟩
  · intro h
    simp [Rule.SatisfiesCtxInclusion] at h
  · intro h
    simp [Rule.SatisfiesCtxInclusion] at h

/-! ### Part 4: Independence of Exponential De Morgan Duality `perpQuestToBangPerp` -/

/-- Classical Linear Logic natural deduction without the exponential De Morgan axiom
`(?φ)^\bot ⊢ !(φ^\bot)` (`LLProvable.perpQuestToBangPerp`). -/
inductive LLProvableNoDeMorgan {At : Type u} : Multiset (Formula At) → Formula At → Prop
  /-- Identity axiom: `φ ⊢ φ`. -/
  | ax (φ : Formula At) : LLProvableNoDeMorgan {φ} φ
  /-- Cut rule. -/
  | cut {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ φ → LLProvableNoDeMorgan (φ ::ₘ Δ) ψ →
      LLProvableNoDeMorgan (Γ + Δ) ψ
  /-- Reductio ad absurdum. -/
  | raa {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvableNoDeMorgan (φ.perp ::ₘ Γ) .bot → LLProvableNoDeMorgan Γ φ
  /-- Linear negation introduction. -/
  | perpIntro {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvableNoDeMorgan (φ ::ₘ Γ) .bot → LLProvableNoDeMorgan Γ φ.perp
  /-- Linear negation elimination. -/
  | perpElim {Γ Δ : Multiset (Formula At)} {φ : Formula At} :
      LLProvableNoDeMorgan Γ φ → LLProvableNoDeMorgan Δ φ.perp →
      LLProvableNoDeMorgan (Γ + Δ) .bot
  /-- Tensor introduction. -/
  | tensorIntro {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ φ → LLProvableNoDeMorgan Δ ψ →
      LLProvableNoDeMorgan (Γ + Δ) (φ.tensor ψ)
  /-- Tensor elimination. -/
  | tensorElim {Γ Δ : Multiset (Formula At)} {φ ψ χ : Formula At} :
      LLProvableNoDeMorgan Γ (φ.tensor ψ) → LLProvableNoDeMorgan (φ ::ₘ ψ ::ₘ Δ) χ →
      LLProvableNoDeMorgan (Γ + Δ) χ
  /-- Multiplicative unit introduction. -/
  | oneIntro : LLProvableNoDeMorgan 0 .one
  /-- Multiplicative unit elimination. -/
  | oneElim {Γ Δ : Multiset (Formula At)} {χ : Formula At} :
      LLProvableNoDeMorgan Γ .one → LLProvableNoDeMorgan Δ χ →
      LLProvableNoDeMorgan (Γ + Δ) χ
  /-- Par introduction. -/
  | parrIntro {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan (φ.perp ::ₘ ψ.perp ::ₘ Γ) .bot →
      LLProvableNoDeMorgan Γ (φ.parr ψ)
  /-- Par elimination. -/
  | parrElim {Γ Δ Θ : Multiset (Formula At)} {φ ψ χ : Formula At} :
      LLProvableNoDeMorgan Γ (φ.parr ψ) → LLProvableNoDeMorgan (φ ::ₘ Δ) .bot →
      LLProvableNoDeMorgan (ψ ::ₘ Θ) χ → LLProvableNoDeMorgan (Γ + Δ + Θ) χ
  /-- Additive conjunction introduction. -/
  | withIntro {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ φ → LLProvableNoDeMorgan Γ ψ →
      LLProvableNoDeMorgan Γ (φ.withOp ψ)
  /-- Left additive conjunction elimination. -/
  | withElimLeft {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ (φ.withOp ψ) → LLProvableNoDeMorgan Γ φ
  /-- Right additive conjunction elimination. -/
  | withElimRight {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ (φ.withOp ψ) → LLProvableNoDeMorgan Γ ψ
  /-- Left additive disjunction introduction. -/
  | oplusIntroLeft {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ φ → LLProvableNoDeMorgan Γ (φ.oplus ψ)
  /-- Right additive disjunction introduction. -/
  | oplusIntroRight {Γ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ ψ → LLProvableNoDeMorgan Γ (φ.oplus ψ)
  /-- Additive disjunction elimination. -/
  | oplusElim {Γ Δ : Multiset (Formula At)} {φ ψ χ : Formula At} :
      LLProvableNoDeMorgan Γ (φ.oplus ψ) → LLProvableNoDeMorgan (φ ::ₘ Δ) χ →
      LLProvableNoDeMorgan (ψ ::ₘ Δ) χ → LLProvableNoDeMorgan (Γ + Δ) χ
  /-- Additive truth introduction. -/
  | topIntro (Γ : Multiset (Formula At)) : LLProvableNoDeMorgan Γ .top
  /-- Additive falsity elimination. -/
  | zeroElim {Γ Δ : Multiset (Formula At)} {χ : Formula At} :
      LLProvableNoDeMorgan Γ .zero → LLProvableNoDeMorgan (Γ + Δ) χ
  /-- Exponential promotion (`!I`). -/
  | bangIntro {Γs : List (Multiset (Formula At))} {ψs : List (Formula At)} {φ : Formula At}
      (hlen : Γs.length = ψs.length) :
      (∀ i : Fin ψs.length,
        LLProvableNoDeMorgan (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))
          (ψs[i.1]'i.2).bang) →
      LLProvableNoDeMorgan (Multiset.ofList (ψs.map Formula.bang)) φ →
      LLProvableNoDeMorgan Γs.sum φ.bang
  /-- Exponential dereliction (`!E`). -/
  | bangElim {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvableNoDeMorgan Γ φ.bang → LLProvableNoDeMorgan Γ φ
  /-- Exponential weakening (`Wk`). -/
  | wk {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ φ.bang → LLProvableNoDeMorgan Δ ψ →
      LLProvableNoDeMorgan (Γ + Δ) ψ
  /-- Exponential contraction (`Ctr`). -/
  | ctr {Γ Δ : Multiset (Formula At)} {φ ψ : Formula At} :
      LLProvableNoDeMorgan Γ φ.bang →
      LLProvableNoDeMorgan (φ.bang ::ₘ φ.bang ::ₘ Δ) ψ →
      LLProvableNoDeMorgan (Γ + Δ) ψ
  /-- Why-not introduction (`?I`). -/
  | questIntro {Γ : Multiset (Formula At)} {φ : Formula At} :
      LLProvableNoDeMorgan Γ φ → LLProvableNoDeMorgan Γ φ.quest
  /-- Why-not elimination (`?E`). -/
  | questElim {Γ : Multiset (Formula At)} {Δs : List (Multiset (Formula At))}
      {ψs : List (Formula At)} {φ χ : Formula At}
      (hlen : Δs.length = ψs.length)
      (hχ : χ = .bot ∨ ∃ δ, χ = Formula.quest δ) :
      LLProvableNoDeMorgan Γ φ.quest →
      (∀ i : Fin ψs.length,
        LLProvableNoDeMorgan (Δs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))
          (ψs[i.1]'i.2).bang) →
      LLProvableNoDeMorgan (φ ::ₘ Multiset.ofList (ψs.map Formula.bang)) χ →
      LLProvableNoDeMorgan (Γ + Δs.sum) χ

/-- Non-De-Morgan interpretation in `powersetBoolTrivialJSpace` using `I_! = {1}` for `!` and
`I_? = Set.univ` (so `?X = X`) for `?`. -/
private def interpNoDeMorgan : Formula Unit → powersetBoolTrivialJSpace.Fact
  | .atom _ => ⟨powersetBoolFactA, isFact_powersetBoolTrivialJ_factA⟩
  | .perp φ => (interpNoDeMorgan φ).perp
  | .tensor φ ψ => (interpNoDeMorgan φ).tensor (interpNoDeMorgan ψ)
  | .one => PhaseSpace.Fact.one powersetBoolTrivialJSpace
  | .parr φ ψ => (interpNoDeMorgan φ).parr (interpNoDeMorgan ψ)
  | .bot => PhaseSpace.Fact.bot powersetBoolTrivialJSpace
  | .oplus φ ψ => (interpNoDeMorgan φ).oplus (interpNoDeMorgan ψ)
  | .zero => PhaseSpace.Fact.zero powersetBoolTrivialJSpace
  | .withOp φ ψ => (interpNoDeMorgan φ).withOp (interpNoDeMorgan ψ)
  | .top => PhaseSpace.Fact.top powersetBoolTrivialJSpace
  | .bang φ => (interpNoDeMorgan φ).bang
  | .quest φ => interpNoDeMorgan φ

private theorem zero_le_fact (X : powersetBoolTrivialJSpace.Fact) :
    (PhaseSpace.Fact.zero powersetBoolTrivialJSpace : Set (InterSet Bool)) ⊆
      (X : Set (InterSet Bool)) := by
  have hsub : (X.perp : Set (InterSet Bool)) ⊆ Set.univ := Set.subset_univ _
  have horth := powersetBoolTrivialJSpace.orth_anti hsub
  change powersetBoolTrivialJSpace.orth Set.univ ⊆
      powersetBoolTrivialJSpace.biorth (X : Set (InterSet Bool)) at horth
  rwa [X.biorth_coe] at horth

private theorem list_prod_map_bang_subset {Γs : List (Multiset (Formula Unit))}
    {ψs : List (Formula Unit)} (hlen : Γs.length = ψs.length)
    (ih : ∀ i : Fin ψs.length,
      ((Multiset.map interpNoDeMorgan
          (Γs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))).prod : Set (InterSet Bool)) ⊆
        ((interpNoDeMorgan (ψs[i.1]'i.2).bang : powersetBoolTrivialJSpace.Fact) :
          Set (InterSet Bool))) :
    ((Multiset.map interpNoDeMorgan Γs.sum).prod : Set (InterSet Bool)) ⊆
      ((Multiset.map interpNoDeMorgan (Multiset.ofList (ψs.map Formula.bang))).prod :
        Set (InterSet Bool)) := by
  induction ψs generalizing Γs with
  | nil =>
    cases Γs with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons ψ ψs ih_list =>
    cases Γs with
    | nil => simp at hlen
    | cons Γ Γs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hcons : Multiset.ofList ((ψ :: ψs).map Formula.bang) =
          ψ.bang ::ₘ Multiset.ofList (ψs.map Formula.bang) := rfl
      rw [List.sum_cons, Multiset.map_add, Multiset.prod_add, hcons,
        Multiset.map_cons, Multiset.prod_cons]
      have h0 : ((Multiset.map interpNoDeMorgan Γ).prod : Set (InterSet Bool)) ⊆
          (interpNoDeMorgan ψ.bang : Set (InterSet Bool)) := by
        simpa using ih ⟨0, Nat.succ_pos _⟩
      have htail := ih_list hlen (fun i ↦ ih ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      exact PhaseSpace.Fact.tensor_mono h0 htail

private theorem soundness_noDeMorgan {Γ : Multiset (Formula Unit)} {φ : Formula Unit}
    (h : LLProvableNoDeMorgan Γ φ) :
    ((Γ.map interpNoDeMorgan).prod : Set (InterSet Bool)) ⊆
      (interpNoDeMorgan φ : Set (InterSet Bool)) := by
  induction h with
  | ax φ =>
    simp
  | cut _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.prod_add]
    rw [Multiset.map_cons, Multiset.prod_cons] at ih2
    exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono ih1 Set.Subset.rfl) ih2
  | raa _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm] at ih
    exact (PhaseSpace.Fact.le_iff_tensor_perp_le_bot (X := _) (Y := interpNoDeMorgan _)).mpr ih
  | perpIntro _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm] at ih
    exact (PhaseSpace.Fact.tensor_le_bot_iff_le_perp (X := _) (Y := interpNoDeMorgan _)).mp ih
  | perpElim _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.prod_add]
    exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono ih1 ih2)
      (PhaseSpace.Fact.tensor_perp_le_bot _)
  | tensorIntro _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.prod_add]
    exact PhaseSpace.Fact.tensor_mono ih1 ih2
  | tensorElim _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.prod_add]
    simp only [Multiset.map_cons, Multiset.prod_cons] at ih2
    rw [← mul_assoc] at ih2
    exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono ih1 Set.Subset.rfl) ih2
  | oneIntro =>
    simp [interpNoDeMorgan]
  | oneElim _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.prod_add]
    have h1 := PhaseSpace.Fact.tensor_mono ih1 ih2
    rw [interpNoDeMorgan, PhaseSpace.Fact.one_tensor] at h1
    exact h1
  | @parrIntro Γ φ ψ _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at ih
    rw [← mul_assoc, mul_comm _ (Multiset.map interpNoDeMorgan Γ).prod] at ih
    change (((Multiset.map interpNoDeMorgan Γ).prod.tensor
      ((interpNoDeMorgan φ).perp.tensor (interpNoDeMorgan ψ).perp) :
        powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
      (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) at ih
    rw [← PhaseSpace.Fact.parr_perp] at ih
    exact (PhaseSpace.Fact.le_iff_tensor_perp_le_bot (X := _)
      (Y := (interpNoDeMorgan φ).parr (interpNoDeMorgan ψ))).mpr ih
  | @parrElim Γ Δ Θ φ ψ χ _ _ _ ih1 ih2 ih3 =>
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add]
    rw [PhaseSpace.Fact.le_iff_tensor_perp_le_bot]
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm] at ih2
    have hΔ : ((Multiset.map interpNoDeMorgan Δ).prod : Set (InterSet Bool)) ⊆
        ((interpNoDeMorgan φ).perp : Set (InterSet Bool)) :=
      (PhaseSpace.Fact.tensor_le_bot_iff_le_perp (X := _) (Y := interpNoDeMorgan φ)).mp ih2
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm] at ih3
    have hΘχ : (((Multiset.map interpNoDeMorgan Θ).prod * (interpNoDeMorgan χ).perp :
        powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
        ((interpNoDeMorgan ψ).perp : Set (InterSet Bool)) := by
      rw [← PhaseSpace.Fact.tensor_le_bot_iff_le_perp (Y := interpNoDeMorgan ψ)]
      have hstep : ((interpNoDeMorgan ψ * (Multiset.map interpNoDeMorgan Θ).prod *
          (interpNoDeMorgan χ).perp : powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
          ((interpNoDeMorgan χ * (interpNoDeMorgan χ).perp :
            powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) :=
        PhaseSpace.Fact.tensor_mono (by simpa [mul_comm] using ih3) Set.Subset.rfl
      have hbot : ((interpNoDeMorgan χ * (interpNoDeMorgan χ).perp :
          powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
          (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) :=
        PhaseSpace.Fact.tensor_perp_le_bot _
      calc
        (((Multiset.map interpNoDeMorgan Θ).prod * (interpNoDeMorgan χ).perp *
            interpNoDeMorgan ψ : powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool))
          = ((interpNoDeMorgan ψ * (Multiset.map interpNoDeMorgan Θ).prod *
              (interpNoDeMorgan χ).perp :
                powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) := by
            ac_rfl
        _ ⊆ (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) :=
            Set.Subset.trans hstep hbot
    have hprod : (((Multiset.map interpNoDeMorgan Δ).prod *
        ((Multiset.map interpNoDeMorgan Θ).prod * (interpNoDeMorgan χ).perp) :
          powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
        (((interpNoDeMorgan φ).parr (interpNoDeMorgan ψ)).perp : Set (InterSet Bool)) := by
      rw [PhaseSpace.Fact.parr_perp]
      exact PhaseSpace.Fact.tensor_mono hΔ hΘχ
    have hmain : (((Multiset.map interpNoDeMorgan Γ).prod *
        ((Multiset.map interpNoDeMorgan Δ).prod *
          ((Multiset.map interpNoDeMorgan Θ).prod * (interpNoDeMorgan χ).perp)) :
          powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
        (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) := by
      calc
        (((Multiset.map interpNoDeMorgan Γ).prod *
            ((Multiset.map interpNoDeMorgan Δ).prod *
              ((Multiset.map interpNoDeMorgan Θ).prod * (interpNoDeMorgan χ).perp)) :
              powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool))
          ⊆ (((interpNoDeMorgan φ).parr (interpNoDeMorgan ψ) *
              ((interpNoDeMorgan φ).parr (interpNoDeMorgan ψ)).perp :
                powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) :=
            PhaseSpace.Fact.tensor_mono ih1 hprod
        _ ⊆ (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) :=
            PhaseSpace.Fact.tensor_perp_le_bot _
    have hassoc : (((Multiset.map interpNoDeMorgan Γ).prod *
        (Multiset.map interpNoDeMorgan Δ).prod *
        (Multiset.map interpNoDeMorgan Θ).prod).tensor (interpNoDeMorgan χ).perp :
        powersetBoolTrivialJSpace.Fact) =
        (Multiset.map interpNoDeMorgan Γ).prod *
        ((Multiset.map interpNoDeMorgan Δ).prod *
          ((Multiset.map interpNoDeMorgan Θ).prod * (interpNoDeMorgan χ).perp)) := by
      simp only [← PhaseSpace.Fact.mul_eq_tensor]
      ac_rfl
    rwa [← hassoc] at hmain
  | withIntro _ _ ih1 ih2 =>
    exact Set.subset_inter ih1 ih2
  | withElimLeft _ ih =>
    exact Set.Subset.trans ih Set.inter_subset_left
  | withElimRight _ ih =>
    exact Set.Subset.trans ih Set.inter_subset_right
  | oplusIntroLeft _ ih =>
    exact Set.Subset.trans ih
      (Set.Subset.trans Set.subset_union_left (powersetBoolTrivialJSpace.subset_biorth _))
  | oplusIntroRight _ ih =>
    exact Set.Subset.trans ih
      (Set.Subset.trans Set.subset_union_right (powersetBoolTrivialJSpace.subset_biorth _))
  | @oplusElim Γ Δ φ ψ χ _ _ _ ih1 ih2 ih3 =>
    rw [Multiset.map_add, Multiset.prod_add]
    rw [PhaseSpace.Fact.le_iff_tensor_perp_le_bot]
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm] at ih2 ih3
    have hΔφ : (((Multiset.map interpNoDeMorgan Δ).prod * (interpNoDeMorgan χ).perp :
        powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
        ((interpNoDeMorgan φ).perp : Set (InterSet Bool)) := by
      rw [← PhaseSpace.Fact.tensor_le_bot_iff_le_perp (Y := interpNoDeMorgan φ)]
      have hstep : ((interpNoDeMorgan φ * (Multiset.map interpNoDeMorgan Δ).prod *
          (interpNoDeMorgan χ).perp : powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
          ((interpNoDeMorgan χ * (interpNoDeMorgan χ).perp :
            powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) :=
        PhaseSpace.Fact.tensor_mono (by simpa [mul_comm] using ih2) Set.Subset.rfl
      calc
        (((Multiset.map interpNoDeMorgan Δ).prod * (interpNoDeMorgan χ).perp *
            interpNoDeMorgan φ : powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool))
          = ((interpNoDeMorgan φ * (Multiset.map interpNoDeMorgan Δ).prod *
              (interpNoDeMorgan χ).perp :
                powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) := by
            ac_rfl
        _ ⊆ (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) :=
            Set.Subset.trans hstep (PhaseSpace.Fact.tensor_perp_le_bot _)
    have hΔψ : (((Multiset.map interpNoDeMorgan Δ).prod * (interpNoDeMorgan χ).perp :
        powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
        ((interpNoDeMorgan ψ).perp : Set (InterSet Bool)) := by
      rw [← PhaseSpace.Fact.tensor_le_bot_iff_le_perp (Y := interpNoDeMorgan ψ)]
      have hstep : ((interpNoDeMorgan ψ * (Multiset.map interpNoDeMorgan Δ).prod *
          (interpNoDeMorgan χ).perp : powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
          ((interpNoDeMorgan χ * (interpNoDeMorgan χ).perp :
            powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) :=
        PhaseSpace.Fact.tensor_mono (by simpa [mul_comm] using ih3) Set.Subset.rfl
      calc
        (((Multiset.map interpNoDeMorgan Δ).prod * (interpNoDeMorgan χ).perp *
            interpNoDeMorgan ψ : powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool))
          = ((interpNoDeMorgan ψ * (Multiset.map interpNoDeMorgan Δ).prod *
              (interpNoDeMorgan χ).perp :
                powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) := by
            ac_rfl
        _ ⊆ (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) :=
            Set.Subset.trans hstep (PhaseSpace.Fact.tensor_perp_le_bot _)
    have hΔχ : (((Multiset.map interpNoDeMorgan Δ).prod * (interpNoDeMorgan χ).perp :
        powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
        (((interpNoDeMorgan φ).oplus (interpNoDeMorgan ψ)).perp : Set (InterSet Bool)) := by
      rw [PhaseSpace.Fact.oplus_perp]
      exact Set.subset_inter hΔφ hΔψ
    have hmain : (((Multiset.map interpNoDeMorgan Γ).prod *
        ((Multiset.map interpNoDeMorgan Δ).prod * (interpNoDeMorgan χ).perp) :
          powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool)) ⊆
        (PhaseSpace.Fact.bot powersetBoolTrivialJSpace : Set (InterSet Bool)) :=
      Set.Subset.trans (PhaseSpace.Fact.tensor_mono ih1 hΔχ)
        (PhaseSpace.Fact.tensor_perp_le_bot _)
    have hassoc : (((Multiset.map interpNoDeMorgan Γ).prod *
        (Multiset.map interpNoDeMorgan Δ).prod).tensor (interpNoDeMorgan χ).perp :
        powersetBoolTrivialJSpace.Fact) =
        (Multiset.map interpNoDeMorgan Γ).prod *
        ((Multiset.map interpNoDeMorgan Δ).prod * (interpNoDeMorgan χ).perp) := by
      simp only [← PhaseSpace.Fact.mul_eq_tensor]
      ac_rfl
    rwa [← hassoc] at hmain
  | topIntro _ =>
    exact Set.subset_univ _
  | zeroElim _ ih =>
    rw [Multiset.map_add, Multiset.prod_add]
    calc
      (((Multiset.map interpNoDeMorgan _).prod * (Multiset.map interpNoDeMorgan _).prod :
          powersetBoolTrivialJSpace.Fact) : Set (InterSet Bool))
        ⊆ ((PhaseSpace.Fact.zero powersetBoolTrivialJSpace *
            (Multiset.map interpNoDeMorgan _).prod : powersetBoolTrivialJSpace.Fact) :
            Set (InterSet Bool)) :=
          PhaseSpace.Fact.tensor_mono ih Set.Subset.rfl
      _ = (PhaseSpace.Fact.zero powersetBoolTrivialJSpace : Set (InterSet Bool)) := by
          simp
      _ ⊆ (interpNoDeMorgan _ : Set (InterSet Bool)) := zero_le_fact _
  | @bangIntro Γs ψs φ hlen _ _ ih1 ih2 =>
    have hΓs := list_prod_map_bang_subset hlen ih1
    have hS : ∀ s ∈ Multiset.map interpNoDeMorgan (Multiset.ofList (ψs.map Formula.bang)),
        ∃ m : powersetBoolTrivialJSpace.Fact, s = m.bang := by
      intro s hs
      rcases Multiset.mem_map.mp hs with ⟨χ, hχ, rfl⟩
      rcases List.mem_map.mp (Multiset.mem_coe.mp hχ) with ⟨ψ, _, rfl⟩
      exact ⟨interpNoDeMorgan ψ, rfl⟩
    exact Set.Subset.trans hΓs (PhaseSpace.Fact.multiset_prod_le_bang hS ih2)
  | bangElim _ ih =>
    exact Set.Subset.trans ih (PhaseSpace.Fact.bang_le _)
  | wk _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.prod_add]
    exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono ih1 ih2)
      (PhaseSpace.Fact.bang_tensor_le _ _)
  | @ctr Γ Δ φ ψ _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.prod_add]
    simp only [Multiset.map_cons, Multiset.prod_cons] at ih2
    have hdup := PhaseSpace.Fact.bang_le_bang_tensor_bang (interpNoDeMorgan φ)
    have h1 := Set.Subset.trans ih1 hdup
    rw [← mul_assoc] at ih2
    exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono h1 Set.Subset.rfl) ih2
  | questIntro _ ih =>
    exact ih
  | @questElim Γ Δs ψs φ χ hlen _ _ _ _ ihq ihp ihb =>
    rw [Multiset.map_add, Multiset.prod_add]
    have hΔs := list_prod_map_bang_subset hlen ihp
    have hprod := PhaseSpace.Fact.tensor_mono ihq hΔs
    simp only [Multiset.map_cons, Multiset.prod_cons] at ihb
    exact Set.Subset.trans hprod ihb

/-- Independence of `LLProvable.perpQuestToBangPerp`: without the exponential De Morgan axiom,
`{(?p)^\bot} ⊢ !(p^\bot)` is not derivable in `LLProvableNoDeMorgan`. -/
theorem not_llProvableNoDeMorgan_perpQuestToBangPerp (p : Unit) :
    ¬ LLProvableNoDeMorgan {(Formula.atom p).quest.perp} (Formula.atom p).perp.bang := by
  intro h
  have hsub := soundness_noDeMorgan h
  rw [Multiset.map_singleton, Multiset.prod_singleton] at hsub
  have hmem : (⟨{true}⟩ : InterSet Bool) ∈
      ((interpNoDeMorgan (Formula.atom p).quest.perp : powersetBoolTrivialJSpace.Fact) :
        Set (InterSet Bool)) := by
    change (⟨{true}⟩ : InterSet Bool) ∈ phaseOrth powersetBoolBot powersetBoolFactA
    rw [phaseOrth_powersetBool_factA]
    exact Or.inr rfl
  have hmemBang := hsub hmem
  have hinter : powersetBoolFactB ∩ powersetBoolTrivialJSpace.I = ∅ := by
    ext ⟨s⟩
    change (⟨s⟩ : InterSet Bool) ∈ ({⟨∅⟩, ⟨{true}⟩} : Set (InterSet Bool)) ∧
        (⟨s⟩ : InterSet Bool) ∈ powersetBoolTrivialJSpace.I ↔ False
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, PhaseSpace.I_def, Set.mem_inter_iff,
      iff_false, not_and]
    rintro (h0 | h1) _ hJ
    · have hs1 : s = Set.univ := congrArg InterSet.set (Submonoid.mem_bot.mp hJ)
      have hs0 : s = ∅ := congrArg InterSet.set h0
      exact (hs0 ▸ hs1 ▸ Set.mem_univ false : false ∈ (∅ : Set Bool))
    · have hs1 : s = Set.univ := congrArg InterSet.set (Submonoid.mem_bot.mp hJ)
      have hst : s = {true} := congrArg InterSet.set h1
      have hfs : false ∈ ({true} : Set Bool) := hst ▸ hs1 ▸ Set.mem_univ false
      simp at hfs
  have hbot :
      ((interpNoDeMorgan (Formula.atom p).perp.bang : powersetBoolTrivialJSpace.Fact) :
        Set (InterSet Bool)) = powersetBoolBot := by
    change powersetBoolTrivialJSpace.biorth
        (phaseOrth powersetBoolBot powersetBoolFactA ∩ powersetBoolTrivialJSpace.I) =
      powersetBoolBot
    rw [phaseOrth_powersetBool_factA, hinter]
    change powersetBoolTrivialJSpace.orth (powersetBoolTrivialJSpace.orth ∅) = powersetBoolBot
    rw [powersetBoolTrivialJSpace.orth_empty]
    exact phaseOrth_powersetBool_univ
  rw [hbot] at hmemBang
  change (⟨{true}⟩ : InterSet Bool) ∈ ({⟨∅⟩} : Set (InterSet Bool)) at hmemBang
  rw [Set.mem_singleton_iff, InterSet.ext_iff] at hmemBang
  change ({true} : Set Bool) = ∅ at hmemBang
  exact (hmemBang ▸ Set.mem_singleton true : true ∈ (∅ : Set Bool))

end Papers.arxiv_2606_13855
