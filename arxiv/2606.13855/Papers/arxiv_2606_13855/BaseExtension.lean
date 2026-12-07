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
public import Papers.arxiv_2606_13855.PhaseSemantics

/-!
# Base-Extension Semantics for Classical Linear Logic

This module formalizes Section 2.3 and the structural lemmas of Appendix A of Ekaterina
Piotrovskaya, *From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v2`):

- Two-zone atomic sequents `L; K ⊢ p` (`Sequent Atom`) and atomic inference rules (`Rule Atom`),
  with standard rules `Ax`, `Subs`, `Wk`, and `Ctr`.
- Atomic bases `Base At Atom` closed under `Ax` and `Subs` with a designated falsity atom `bot` and
  atom valuation `val : At → Atom`, together with the induced formula interpretation
  `Base.interpFormula : Formula At → Formula Atom`.
- Structural atoms (`Base.IsStructural`) and structural atomic multisets
  (`Base.IsStructuralMultiset`), base extensions (`Base.IsExtension`), and atomic derivability
  (`Base.Derives`), including the CSL-deadline deduction example (`cslExampleBase`,
  `derives_cslExample_s`).
- The base-extension support relation `Base.Supports` (`\Vdash_\bb^L \phi`) for all classical
  linear logic connectives and exponentials (`!`, `?`), multiset support `Base.SupportsMultiset`,
  and inference support `Base.ContextSupports` (`\Gamma \Vdash_\bb^L \phi`), together with
  validity in a base (`Base.IsValidInBase`), universal validity (`IsValidInference`), and
  intersupport (`Base.Intersupported`).
- Promotion on structural contexts (`supports_bang_of_isStructuralMultiset`), monotonicity
  (`Supports.mono`, `ContextSupports.mono`), characterization of `(!φ)^\bot`
  (`supports_perp_bang_iff`, `contextSupports_bang_perp_bang_iff`), reductio ad absurdum
  (`supports_of_perp_contextSupports_bot`), generic elimination lemmas for `⊗`, `⊸` / `⅋`, `1`,
  `⊕`, and `0`, and the context-shifting equivalence
  `\Gamma \Vdash_\bb^K \phi ↔ \Gamma, K \Vdash_\bb^\varnothing \phi`.

## Main declarations

- `Papers.arxiv_2606_13855.Sequent`, `Papers.arxiv_2606_13855.Rule`
- `Papers.arxiv_2606_13855.Base`, `Papers.arxiv_2606_13855.Base.interpFormula`,
  `Papers.arxiv_2606_13855.Base.IsStructural`,
  `Papers.arxiv_2606_13855.Base.IsStructuralMultiset`,
  `Papers.arxiv_2606_13855.Base.IsExtension`, `Papers.arxiv_2606_13855.Base.Derives`
- `Papers.arxiv_2606_13855.cslExampleBase`, `Papers.arxiv_2606_13855.derives_cslExample_s`
- `Papers.arxiv_2606_13855.Base.Supports`, `Papers.arxiv_2606_13855.Base.SupportsMultiset`,
  `Papers.arxiv_2606_13855.Base.ContextSupports`,
  `Papers.arxiv_2606_13855.Base.IsValidInBase`, `Papers.arxiv_2606_13855.IsValidInference`,
  `Papers.arxiv_2606_13855.Base.Intersupported`
- `Papers.arxiv_2606_13855.Base.supports_bang_of_isStructuralMultiset`,
  `Papers.arxiv_2606_13855.Base.Supports.mono`,
  `Papers.arxiv_2606_13855.Base.ContextSupports.mono`,
  `Papers.arxiv_2606_13855.Base.supports_perp_bang_iff`,
  `Papers.arxiv_2606_13855.Base.contextSupports_bang_perp_bang_iff`,
  `Papers.arxiv_2606_13855.Base.supports_of_perp_contextSupports_bot`,
  `Papers.arxiv_2606_13855.Base.supports_of_supports_tensor`,
  `Papers.arxiv_2606_13855.Base.supports_of_supports_lolli`,
  `Papers.arxiv_2606_13855.Base.supports_of_supports_one`,
  `Papers.arxiv_2606_13855.Base.supports_of_supports_oplus`,
  `Papers.arxiv_2606_13855.Base.supports_of_supports_zero`,
  `Papers.arxiv_2606_13855.Base.contextSupports_iff_add_atoms_empty`

## Source correspondence

- `arxiv_main.tex`:
  - Section 2.3 (lines 271–306): `Sequent`, `Rule`, `Base` (repaired; see Formalization Notes)
  - Definition (Interpretation, lines 309–316):
    `Base.interpFormula`
  - Definition (Structural atoms, lines 323–343):
    `Base.IsStructural`, `Base.IsStructuralMultiset`
  - Definition (Extensions, lines 347–349): `Base.IsExtension` (repaired; see Formalization Notes)
  - Definition (Derivability in a base, lines 351–365): `Base.Derives`
  - Example (lines 367–398): `CslAtom`, `cslExampleBase`, `derives_cslExample_s`
  - Definition (Support, lines 401–429): `Base.Supports`,
    `Base.SupportsMultiset`, `Base.ContextSupports`
  - Definitions (Validity in a base, Validity, lines 433–442): `Base.IsValidInBase`,
    `IsValidInference`, `Base.Intersupported`, `Base.contextSupports_iff_add_atoms_empty`
  - Lemma 2.17 (lines 445–451):
    `Base.supports_bang_of_isStructuralMultiset`
  - Lemma A.1 (Monotonicity, lines 933–935): `Base.Supports.mono`,
    `Base.ContextSupports.mono`
  - Lemma A.2 (lines 937–945): `Base.supports_perp_bang_iff`
  - Corollary A.3 (lines 947–949):
    `Base.contextSupports_bang_perp_bang_iff`
  - Lemma A.4 (lines 951–962): `Base.supports_of_perp_contextSupports_bot`
  - Lemmas A.5–A.9 (lines 966–991):
    `Base.supports_of_supports_tensor`, `Base.supports_of_supports_lolli`,
    `Base.supports_of_supports_one`, `Base.supports_of_supports_oplus`,
    `Base.supports_of_supports_zero`

## Formalization Notes

1. **Structural-atom preservation in extensions**: In `arXiv:2606.13855v2`, Definition 2.11
   (Extensions, lines 347–349) defines `C ⊇ B` without requiring that `C` preserve the set of
   structural atoms of `B`. Combined with the exponential support clauses `(!)` and `(?)` of
   Definition 2.14 (lines 423–425), which quantify over multisets `S` structural in `B`,
   monotonicity and soundness fail unless base extensions preserve structural atoms (see
   `ErrataCounterexamples.lean` and `README.md#formalization-notes`). Here `Base.IsExtension`
   incorporates the repair `∀ p, C.IsStructural p ↔ B.IsStructural p`.
2. **Context-inclusion side condition on atomic rules**: Section 2.3 (line 271) literally states
   `L_{n+1} ⊆ ⊎_{i=1}^n L_i` on atomic rules, which is contradicted by the paper's own axiom rule
   `Ax` (`p ⊢ p`, line 293), the zero-premise rules of Example 2.13 (line 368), and the `⊤I`/`0E`
   rules of the simulation base (Definition A.11, line 1030). Accordingly, `Rule` omits this side
   condition (see `ErrataCounterexamples.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_13855

universe u v w

/-! ### Section 2.3: Atomic Sequents, Rules, and Bases -/

/-- An atomic sequent `L; K ⊢ p` over an atom carrier `Atom`, where `ctx = L` is the undischarged
context multiset, `discharged = K` is the multiset of hypotheses discharged at rule application,
and `conclusion = p` is the concluded atom. -/
@[ext]
structure Sequent (Atom : Type u) where
  /-- Undischarged context multiset `L`. -/
  ctx : Multiset Atom
  /-- Discharged hypothesis multiset `K`. -/
  discharged : Multiset Atom
  /-- Concluded atom `p`. -/
  conclusion : Atom

namespace Sequent

variable {Atom : Type u}

/-- A sequent `L ⊢ p` with empty discharged zone `K = ∅`. -/
@[expose]
def ofCtx (L : Multiset Atom) (p : Atom) : Sequent Atom :=
  ⟨L, 0, p⟩

@[simp, grind =]
theorem ctx_ofCtx (L : Multiset Atom) (p : Atom) : (ofCtx L p).ctx = L := rfl

@[simp, grind =]
theorem discharged_ofCtx (L : Multiset Atom) (p : Atom) : (ofCtx L p).discharged = 0 := rfl

@[simp, grind =]
theorem conclusion_ofCtx (L : Multiset Atom) (p : Atom) : (ofCtx L p).conclusion = p := rfl

end Sequent

/-- An atomic inference rule over `Atom`, consisting of a list of premise sequents
`{L_i; K_i ⊢ p_i}_{i=1..n}` and a conclusion sequent `L_{n+1} ⊢ p_{n+1}`. -/
@[ext]
structure Rule (Atom : Type u) where
  /-- Premise sequents `L_i; K_i ⊢ p_i`. -/
  premises : List (Sequent Atom)
  /-- Conclusion context multiset `L_{n+1}`. -/
  conclusionCtx : Multiset Atom
  /-- Concluded atom `p_{n+1}`. -/
  conclusionAtom : Atom

namespace Rule

variable {Atom : Type u}

/-- The axiom rule `Ax` concluding `p ⊢ p` from zero premises. -/
@[expose]
def ax (p : Atom) : Rule Atom where
  premises := []
  conclusionCtx := {p}
  conclusionAtom := p

/-- The substitution rule `Subs` concluding `K, L ⊢ r` from `K ⊢ p` and `L; p ⊢ r`. -/
@[expose]
def subs (K L : Multiset Atom) (p r : Atom) : Rule Atom where
  premises := [Sequent.ofCtx K p, ⟨L, {p}, r⟩]
  conclusionCtx := K + L
  conclusionAtom := r

/-- The weakening rule `Wk` for atom `p` with respect to conclusion `bot`: from `L ⊢ p` and
`K ⊢ bot`, conclude `L, K ⊢ bot`. -/
@[expose]
def wk (L K : Multiset Atom) (p bot : Atom) : Rule Atom where
  premises := [Sequent.ofCtx L p, Sequent.ofCtx K bot]
  conclusionCtx := L + K
  conclusionAtom := bot

/-- The contraction rule `Ctr` for atom `p` with respect to conclusion `bot`: from `L ⊢ p` and
`K; p, p ⊢ bot`, conclude `L, K ⊢ bot`. -/
@[expose]
def ctr (L K : Multiset Atom) (p bot : Atom) : Rule Atom where
  premises := [Sequent.ofCtx L p, ⟨K, p ::ₘ {p}, bot⟩]
  conclusionCtx := L + K
  conclusionAtom := bot

@[simp, grind =]
theorem premises_ax (p : Atom) : (ax p).premises = [] := rfl

@[simp, grind =]
theorem conclusionCtx_ax (p : Atom) : (ax p).conclusionCtx = {p} := rfl

@[simp, grind =]
theorem conclusionAtom_ax (p : Atom) : (ax p).conclusionAtom = p := rfl

@[simp, grind =]
theorem premises_subs (K L : Multiset Atom) (p r : Atom) :
    (subs K L p r).premises = [Sequent.ofCtx K p, ⟨L, {p}, r⟩] := rfl

@[simp, grind =]
theorem conclusionCtx_subs (K L : Multiset Atom) (p r : Atom) :
    (subs K L p r).conclusionCtx = K + L := rfl

@[simp, grind =]
theorem conclusionAtom_subs (K L : Multiset Atom) (p r : Atom) :
    (subs K L p r).conclusionAtom = r := rfl

@[simp, grind =]
theorem premises_wk (L K : Multiset Atom) (p bot : Atom) :
    (wk L K p bot).premises = [Sequent.ofCtx L p, Sequent.ofCtx K bot] := rfl

@[simp, grind =]
theorem conclusionCtx_wk (L K : Multiset Atom) (p bot : Atom) :
    (wk L K p bot).conclusionCtx = L + K := rfl

@[simp, grind =]
theorem conclusionAtom_wk (L K : Multiset Atom) (p bot : Atom) :
    (wk L K p bot).conclusionAtom = bot := rfl

@[simp, grind =]
theorem premises_ctr (L K : Multiset Atom) (p bot : Atom) :
    (ctr L K p bot).premises = [Sequent.ofCtx L p, ⟨K, p ::ₘ {p}, bot⟩] := rfl

@[simp, grind =]
theorem conclusionCtx_ctr (L K : Multiset Atom) (p bot : Atom) :
    (ctr L K p bot).conclusionCtx = L + K := rfl

@[simp, grind =]
theorem conclusionAtom_ctr (L K : Multiset Atom) (p bot : Atom) :
    (ctr L K p bot).conclusionAtom = bot := rfl

end Rule

/-- An atomic base `ℬ = (At_ℬ, Rule_ℬ, ⊥, ♭)` over propositional atoms `At` and base-atom carrier
`Atom`, closed under `Ax` and `Subs` and equipped with a designated falsity atom `bot : Atom` and
valuation `val : At → Atom`. -/
@[ext]
structure Base (At : Type u) (Atom : Type v) where
  /-- The set `Rule_ℬ` of atomic rules of the base. -/
  rules : Set (Rule Atom)
  /-- The designated falsity atom `⊥ ∈ At_ℬ`. -/
  bot : Atom
  /-- The valuation function `♭ : At → At_ℬ`. -/
  val : At → Atom
  /-- Closure under the axiom rule `Ax`. -/
  ax_mem : ∀ p : Atom, Rule.ax p ∈ rules
  /-- Closure under the substitution rule `Subs`. -/
  subs_mem : ∀ (K L : Multiset Atom) (p r : Atom), Rule.subs K L p r ∈ rules

namespace Base

variable {At : Type u} {Atom : Type v} (B : Base At Atom)

/-- Recursive interpretation `(-)^\flat` of linear logic formulas over `At` into formulas over the
base's atom carrier `Atom`. -/
@[expose]
def interpFormula (A : Formula At) : Formula Atom :=
  A.map B.val

/-- Definitional unfolding of `Base.interpFormula`. -/
theorem interpFormula_def (A : Formula At) : B.interpFormula A = A.map B.val := rfl

@[simp, grind =]
theorem interpFormula_atom (a : At) : B.interpFormula (.atom a) = .atom (B.val a) := rfl

@[simp, grind =]
theorem interpFormula_perp (A : Formula At) :
    B.interpFormula A.perp = (B.interpFormula A).perp := rfl

@[simp, grind =]
theorem interpFormula_tensor (A C : Formula At) :
    B.interpFormula (A.tensor C) = (B.interpFormula A).tensor (B.interpFormula C) := rfl

@[simp, grind =]
theorem interpFormula_one : B.interpFormula .one = .one := rfl

@[simp, grind =]
theorem interpFormula_parr (A C : Formula At) :
    B.interpFormula (A.parr C) = (B.interpFormula A).parr (B.interpFormula C) := rfl

@[simp, grind =]
theorem interpFormula_bot : B.interpFormula .bot = .bot := rfl

@[simp, grind =]
theorem interpFormula_oplus (A C : Formula At) :
    B.interpFormula (A.oplus C) = (B.interpFormula A).oplus (B.interpFormula C) := rfl

@[simp, grind =]
theorem interpFormula_zero : B.interpFormula .zero = .zero := rfl

@[simp, grind =]
theorem interpFormula_withOp (A C : Formula At) :
    B.interpFormula (A.withOp C) = (B.interpFormula A).withOp (B.interpFormula C) := rfl

@[simp, grind =]
theorem interpFormula_top : B.interpFormula .top = .top := rfl

@[simp, grind =]
theorem interpFormula_bang (A : Formula At) :
    B.interpFormula A.bang = (B.interpFormula A).bang := rfl

@[simp, grind =]
theorem interpFormula_quest (A : Formula At) :
    B.interpFormula A.quest = (B.interpFormula A).quest := rfl

/-- An atom `p : Atom` is *structural in `B`* if the weakening and contraction rules for `p`
(with conclusion `B.bot`) are present in `B.rules` for all atomic multisets `L, K`. -/
@[expose]
def IsStructural (p : Atom) : Prop :=
  ∀ L K : Multiset Atom, Rule.wk L K p B.bot ∈ B.rules ∧ Rule.ctr L K p B.bot ∈ B.rules

theorem isStructural_iff (p : Atom) :
    B.IsStructural p ↔
      ∀ L K : Multiset Atom, Rule.wk L K p B.bot ∈ B.rules ∧ Rule.ctr L K p B.bot ∈ B.rules :=
  Iff.rfl

/-- An atomic multiset `S` is *structural in `B`* if every atom `s ∈ S` is structural in `B`. -/
@[expose]
def IsStructuralMultiset (S : Multiset Atom) : Prop :=
  ∀ s ∈ S, B.IsStructural s

theorem isStructuralMultiset_iff (S : Multiset Atom) :
    B.IsStructuralMultiset S ↔ ∀ s ∈ S, B.IsStructural s := Iff.rfl

@[simp]
theorem isStructuralMultiset_zero : B.IsStructuralMultiset 0 := by
  intro s hs
  exact False.elim (Multiset.notMem_zero s hs)

@[simp, grind =]
theorem isStructuralMultiset_singleton {p : Atom} :
    B.IsStructuralMultiset {p} ↔ B.IsStructural p := by
  simp only [IsStructuralMultiset, Multiset.mem_singleton, forall_eq]

@[simp, grind =]
theorem isStructuralMultiset_cons {p : Atom} {S : Multiset Atom} :
    B.IsStructuralMultiset (p ::ₘ S) ↔ B.IsStructural p ∧ B.IsStructuralMultiset S := by
  simp only [IsStructuralMultiset, Multiset.mem_cons, or_imp, forall_and, forall_eq]

@[simp, grind =]
theorem isStructuralMultiset_add {S T : Multiset Atom} :
    B.IsStructuralMultiset (S + T) ↔ B.IsStructuralMultiset S ∧ B.IsStructuralMultiset T := by
  simp only [IsStructuralMultiset, Multiset.mem_add, or_imp, forall_and]

/-- A base `C` is a (structural-preserving) extension of `B` (`C ⊇ B`) if `Rule_C ⊇ Rule_B`,
`⊥_C = ⊥_B`, `♭_C = ♭_B`, and `C` preserves the structural atom classification of `B`. -/
@[expose]
def IsExtension (B C : Base At Atom) : Prop :=
  B.rules ⊆ C.rules ∧ C.bot = B.bot ∧ C.val = B.val ∧
    ∀ p : Atom, C.IsStructural p ↔ B.IsStructural p

theorem isExtension_refl (B : Base At Atom) : B.IsExtension B :=
  ⟨Set.Subset.rfl, rfl, rfl, fun _ ↦ Iff.rfl⟩

theorem IsExtension.trans {B C D : Base At Atom}
    (hBC : B.IsExtension C) (hCD : C.IsExtension D) : B.IsExtension D :=
  ⟨Set.Subset.trans hBC.1 hCD.1, hCD.2.1.trans hBC.2.1, hCD.2.2.1.trans hBC.2.2.1,
    fun p ↦ (hCD.2.2.2 p).trans (hBC.2.2.2 p)⟩

theorem IsExtension.rules_subset {B C : Base At Atom} (h : B.IsExtension C) :
    B.rules ⊆ C.rules := h.1

theorem IsExtension.bot_eq {B C : Base At Atom} (h : B.IsExtension C) :
    C.bot = B.bot := h.2.1

theorem IsExtension.val_eq {B C : Base At Atom} (h : B.IsExtension C) :
    C.val = B.val := h.2.2.1

theorem IsExtension.isStructural_iff {B C : Base At Atom} (h : B.IsExtension C) (p : Atom) :
    C.IsStructural p ↔ B.IsStructural p := h.2.2.2 p

theorem IsExtension.isStructuralMultiset_iff {B C : Base At Atom} (h : B.IsExtension C)
    (S : Multiset Atom) : C.IsStructuralMultiset S ↔ B.IsStructuralMultiset S :=
  forall₂_congr (fun s _ ↦ h.isStructural_iff s)

/-- Atomic derivability `L ⊢_B p` of an atom `p` from an atomic multiset `L` in a base `B`. -/
inductive Derives (B : Base At Atom) : Multiset Atom → Atom → Prop
  /-- Axiom: `p ⊢_B p` for every `p : Atom`. -/
  | ax (p : Atom) : Derives B {p} p
  /-- Rule application: if `r ∈ B.rules` and `L_i + K_i ⊢_B p_i` holds for every premise
  `L_i; K_i ⊢ p_i` of `r`, then `r.conclusionCtx ⊢_B r.conclusionAtom`. -/
  | rule (r : Rule Atom) (hr : r ∈ B.rules)
      (hprem : ∀ s ∈ r.premises, Derives B (s.ctx + s.discharged) s.conclusion) :
      Derives B r.conclusionCtx r.conclusionAtom

namespace Derives

variable {B}

/-- Monotonicity of atomic derivability with respect to base extensions. -/
theorem mono {C : Base At Atom} (hBC : B.IsExtension C) {L : Multiset Atom} {p : Atom}
    (hd : B.Derives L p) : C.Derives L p := by
  induction hd with
  | ax p => exact .ax p
  | rule r hr _ ih => exact .rule r (hBC.rules_subset hr) ih

/-- Substitution (`Subs`) admissibility for atomic derivability: if `K ⊢_B p` and `L, p ⊢_B r`,
then `K, L ⊢_B r`. -/
theorem subs {K L : Multiset Atom} {p r : Atom}
    (h1 : B.Derives K p) (h2 : B.Derives (L + {p}) r) : B.Derives (K + L) r := by
  refine .rule (Rule.subs K L p r) (B.subs_mem K L p r) ?_
  intro s hs
  simp only [Rule.premises_subs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simpa using h1
  · exact h2

/-- Weakening admissibility for a structural atom `p`: if `L ⊢_B p` and `K ⊢_B B.bot`, then
`L, K ⊢_B B.bot`. -/
theorem wk_of_isStructural {L K : Multiset Atom} {p : Atom}
    (hp : B.IsStructural p) (h1 : B.Derives L p) (h2 : B.Derives K B.bot) :
    B.Derives (L + K) B.bot := by
  refine .rule (Rule.wk L K p B.bot) (hp L K).1 ?_
  intro s hs
  simp only [Rule.premises_wk, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simpa using h1
  · simpa using h2

/-- Contraction admissibility for a structural atom `p`: if `L ⊢_B p` and `K, p, p ⊢_B B.bot`,
then `L, K ⊢_B B.bot`. -/
theorem ctr_of_isStructural {L K : Multiset Atom} {p : Atom}
    (hp : B.IsStructural p) (h1 : B.Derives L p) (h2 : B.Derives (K + (p ::ₘ {p})) B.bot) :
    B.Derives (L + K) B.bot := by
  refine .rule (Rule.ctr L K p B.bot) (hp L K).2 ?_
  intro s hs
  simp only [Rule.premises_ctr, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simpa using h1
  · exact h2

/-- Context weakening by a structural multiset `S`: if `K ⊢_B B.bot` and `S` is structural in `B`,
then `S + K ⊢_B B.bot`. -/
theorem wk_multiset_of_isStructuralMultiset {S K : Multiset Atom}
    (hS : B.IsStructuralMultiset S) (hK : B.Derives K B.bot) :
    B.Derives (S + K) B.bot := by
  induction S using Multiset.induction_on with
  | empty => simpa using hK
  | cons s S ih =>
    rw [isStructuralMultiset_cons] at hS
    rw [Multiset.cons_add, ← Multiset.singleton_add]
    exact wk_of_isStructural hS.1 (.ax s) (ih hS.2)

/-- Context contraction on a structural multiset `S`: if `S + S + K ⊢_B B.bot` and `S` is
structural in `B`, then `S + K ⊢_B B.bot`. -/
theorem ctr_multiset_of_isStructuralMultiset {S K : Multiset Atom}
    (hS : B.IsStructuralMultiset S) (hSK : B.Derives (S + S + K) B.bot) :
    B.Derives (S + K) B.bot := by
  induction S using Multiset.induction_on generalizing K with
  | empty => simpa using hSK
  | cons s S ih =>
    rw [isStructuralMultiset_cons] at hS
    have h1 : B.Derives (S + S + (K + (s ::ₘ {s}))) B.bot := by
      have heq :
          (s ::ₘ S) + (s ::ₘ S) + K = S + S + (K + (s ::ₘ {s})) := by
        simp [← Multiset.singleton_add, add_assoc, add_comm, add_left_comm]
      rwa [← heq]
    have h2 : B.Derives (S + K + (s ::ₘ {s})) B.bot := by
      have heq : S + (K + (s ::ₘ {s})) = S + K + (s ::ₘ {s}) := by
        rw [add_assoc]
      rw [← heq]
      exact ih hS.2 h1
    have h3 : B.Derives ({s} + (S + K)) B.bot :=
      ctr_of_isStructural hS.1 (.ax s) h2
    rwa [Multiset.singleton_add, ← Multiset.cons_add] at h3

end Derives

end Base

/-! ### CSL-Deadline Base Deduction Example -/

/-- Atomic propositions for the CSL-deadline base example (electricity outage `p`, Wi-Fi `q`,
Eduroam `r`, CSL deadline `s`, and falsity `bot`). -/
inductive CslAtom : Type
  /-- "There is electricity outage" (`p`). -/
  | p : CslAtom
  /-- "Wi-fi is not working" (`q`). -/
  | q : CslAtom
  /-- "Eduroam is down" (`r`). -/
  | r : CslAtom
  /-- "I will miss the CSL deadline" (`s`). -/
  | s : CslAtom
  /-- Designated falsity atom (`⊥`). -/
  | bot : CslAtom
  deriving DecidableEq

/-- The three custom rules of the CSL-deadline base:
`⊢ (p ⊢ q)`, `⊢ (q ⊢ r)`, and `(p ⊢ r) ⟹ (⊢ s)`. -/
@[expose]
def cslCustomRules : Set (Rule CslAtom) :=
  { ⟨[], {CslAtom.p}, CslAtom.q⟩,
    ⟨[], {CslAtom.q}, CslAtom.r⟩,
    ⟨[Sequent.ofCtx {CslAtom.p} CslAtom.r], 0, CslAtom.s⟩ }

/-- The CSL-deadline base `ℬ = ({p, q, r, s, ⊥}, Rule_ℬ, id)`. -/
@[expose]
def cslExampleBase : Base CslAtom CslAtom where
  rules :=
    cslCustomRules ∪
      {r | ∃ a, r = Rule.ax a} ∪
      {r | ∃ K L a b, r = Rule.subs K L a b}
  bot := CslAtom.bot
  val := id
  ax_mem a := Or.inl (Or.inr ⟨a, rfl⟩)
  subs_mem K L a b := Or.inr ⟨K, L, a, b, rfl⟩

/-- The empty-context sequent `⊢_ℬ s` is derivable in `cslExampleBase`. -/
theorem derives_cslExample_s : cslExampleBase.Derives 0 CslAtom.s := by
  have hpq : cslExampleBase.Derives {CslAtom.p} CslAtom.q := by
    refine .rule ⟨[], {CslAtom.p}, CslAtom.q⟩ (Or.inl (Or.inl (Or.inl rfl))) ?_
    intro s hs
    cases hs
  have hqr : cslExampleBase.Derives {CslAtom.q} CslAtom.r := by
    refine .rule ⟨[], {CslAtom.q}, CslAtom.r⟩ (Or.inl (Or.inl (Or.inr (Or.inl rfl)))) ?_
    intro s hs
    cases hs
  have hpr : cslExampleBase.Derives {CslAtom.p} CslAtom.r := by
    have hsub := hpq.subs (L := 0) (r := CslAtom.r) (by simpa using hqr)
    simpa using hsub
  refine .rule ⟨[Sequent.ofCtx {CslAtom.p} CslAtom.r], 0, CslAtom.s⟩
    (Or.inl (Or.inl (Or.inr (Or.inr rfl)))) ?_
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  simpa using hpr

/-! ### The Support Relation -/

namespace Base

variable {At : Type u} {Atom : Type v}

/-- Atomic-falsity support `⊩_B^L ⊥`: for all `C ⊇ B` and `K`, `⊥, K ⊢_C ⊥` implies `L, K ⊢_C ⊥`. -/
@[expose]
def SupportsBot (B : Base At Atom) (L : Multiset Atom) : Prop :=
  ∀ C : Base At Atom, B.IsExtension C →
    ∀ K : Multiset Atom, C.Derives (C.bot ::ₘ K) C.bot → C.Derives (L + K) C.bot

/-- Atomic-falsity support `⊩_B^L ⊥` is equivalent to atomic derivability `L ⊢_B ⊥`. -/
@[simp, grind =]
theorem supportsBot_iff (B : Base At Atom) (L : Multiset Atom) :
    B.SupportsBot L ↔ B.Derives L B.bot := by
  constructor
  · intro h
    simpa using h B B.isExtension_refl 0 (.ax B.bot)
  · intro h C hBC K hK
    have hL : C.Derives L C.bot := hBC.bot_eq.symm ▸ h.mono hBC
    rw [← Multiset.singleton_add, add_comm {C.bot} K] at hK
    exact hL.subs hK

/-- The single-formula base-extension support relation `⊩_B^L φ` (`B.Supports L φ`) for classical
linear logic formulas `φ : Formula Atom`. -/
@[expose]
def Supports (B : Base At Atom) (L : Multiset Atom) : Formula Atom → Prop
  | .atom p =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ K : Multiset Atom, C.Derives (p ::ₘ K) C.bot → C.Derives (L + K) C.bot
  | .bot => B.SupportsBot L
  | .perp φ =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ K : Multiset Atom, Supports C K φ → C.SupportsBot (L + K)
  | .tensor φ ψ =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, C.IsExtension D →
          ∀ K₁ K₂ : Multiset Atom,
            Supports D K₁ φ → Supports D K₂ ψ → D.SupportsBot (K + K₁ + K₂)) →
        C.SupportsBot (L + K)
  | .one =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ K : Multiset Atom, C.SupportsBot K → C.SupportsBot (L + K)
  | .parr φ ψ =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ K M : Multiset Atom,
        (∀ D : Base At Atom, C.IsExtension D →
          ∀ N : Multiset Atom, Supports D N φ → D.SupportsBot (K + N)) →
        (∀ D : Base At Atom, C.IsExtension D →
          ∀ N : Multiset Atom, Supports D N ψ → D.SupportsBot (M + N)) →
        C.SupportsBot (L + K + M)
  | .withOp φ ψ => Supports B L φ ∧ Supports B L ψ
  | .oplus φ ψ =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, C.IsExtension D →
          ∀ N : Multiset Atom, Supports D N φ → D.SupportsBot (K + N)) →
        (∀ D : Base At Atom, C.IsExtension D →
          ∀ N : Multiset Atom, Supports D N ψ → D.SupportsBot (K + N)) →
        C.SupportsBot (L + K)
  | .top => True
  | .zero => ∀ K : Multiset Atom, B.SupportsBot (L + K)
  | .bang φ =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ K : Multiset Atom,
        (∀ D : Base At Atom, C.IsExtension D →
          ∀ S : Multiset Atom, B.IsStructuralMultiset S →
            Supports D S φ → D.SupportsBot (S + K)) →
        C.SupportsBot (L + K)
  | .quest φ =>
    ∀ C : Base At Atom, B.IsExtension C →
      ∀ S : Multiset Atom, B.IsStructuralMultiset S →
        (∀ D : Base At Atom, C.IsExtension D →
          ∀ N : Multiset Atom, Supports D N φ → D.SupportsBot (S + N)) →
        C.SupportsBot (S + L)

/-- Atomic support clause `(At)`: unfolding of `B.Supports L (.atom p)`. -/
theorem supports_atom_iff (B : Base At Atom) (L : Multiset Atom) (p : Atom) :
    B.Supports L (.atom p) ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K : Multiset Atom, C.Derives (p ::ₘ K) C.bot → C.Derives (L + K) C.bot
    := by rfl

/-- Unfolding of `B.Supports L .bot` as `B.SupportsBot L`. -/
theorem supports_bot_eq (B : Base At Atom) (L : Multiset Atom) :
    B.Supports L .bot = B.SupportsBot L := rfl

/-- Support of `.bot` coincides with support of `.atom B.bot` and with `B.Derives L B.bot`. -/
@[simp, grind =]
theorem supports_bot_iff (B : Base At Atom) (L : Multiset Atom) :
    B.Supports L .bot ↔ B.Derives L B.bot :=
  B.supportsBot_iff L

/-- Support of `.atom B.bot` is equivalent to `B.Derives L B.bot`. -/
@[simp, grind =]
theorem supports_atom_bot_iff (B : Base At Atom) (L : Multiset Atom) :
    B.Supports L (.atom B.bot) ↔ B.Derives L B.bot := by
  constructor
  · intro h
    simpa using h B B.isExtension_refl 0 (.ax B.bot)
  · intro h C hBC K hK
    have hL : C.Derives L B.bot := h.mono hBC
    have hK' : C.Derives (K + {B.bot}) C.bot := by
      rw [add_comm, Multiset.singleton_add]
      exact hK
    exact hL.subs hK'

/-- If `L ⊢_B p`, then `⊩_B^L p`. -/
theorem Derives.supports {B : Base At Atom} {L : Multiset Atom} {p : Atom}
    (h : B.Derives L p) : B.Supports L (.atom p) := by
  intro C hBC K hK
  have hL : C.Derives L p := h.mono hBC
  have hK' : C.Derives (K + {p}) C.bot := by
    rw [add_comm, Multiset.singleton_add]
    exact hK
  exact hL.subs hK'

/-- For every atom `p : Atom`, `⊩_B^{p} p`. -/
theorem supports_singleton_atom (B : Base At Atom) (p : Atom) :
    B.Supports {p} (.atom p) :=
  (Derives.ax (B := B) p).supports

/-- Multiset support `⊩_B^K Γ` (line 1011): `Γ = {γ_1, ..., γ_n}` is supported by
`K = K_1 + ... + K_n` when each `γ_i` is supported by `K_i`. -/
inductive SupportsMultiset (B : Base At Atom) :
    Multiset Atom → Multiset (Formula Atom) → Prop
  /-- Empty formula multiset is supported by the empty atomic multiset. -/
  | empty : SupportsMultiset B 0 0
  /-- Adding a formula `φ` supported by `K₁` to `Γ` supported by `K₂` yields `φ ::ₘ Γ`
  supported by `K₁ + K₂`. -/
  | cons {K₁ K₂ : Multiset Atom} {φ : Formula Atom} {Γ : Multiset (Formula Atom)} :
      B.Supports K₁ φ → SupportsMultiset B K₂ Γ →
      SupportsMultiset B (K₁ + K₂) (φ ::ₘ Γ)

theorem SupportsMultiset.eq_zero_of_zero {B : Base At Atom} {K : Multiset Atom}
    {Δ : Multiset (Formula Atom)} (h : B.SupportsMultiset K Δ) (hΔ : Δ = 0) : K = 0 := by
  induction h with
  | empty => rfl
  | cons _ _ _ => exact False.elim (Multiset.cons_ne_zero hΔ)

@[simp, grind =]
theorem supportsMultiset_zero_iff (B : Base At Atom) (K : Multiset Atom) :
    B.SupportsMultiset K 0 ↔ K = 0 := by
  constructor
  · intro h
    exact h.eq_zero_of_zero rfl
  · rintro rfl
    exact SupportsMultiset.empty (B := B)

theorem SupportsMultiset.exists_of_eq_cons {B : Base At Atom} {K : Multiset Atom}
    {Δ : Multiset (Formula Atom)} (h : B.SupportsMultiset K Δ)
    {φ : Formula Atom} {Γ : Multiset (Formula Atom)} (hΔ : Δ = φ ::ₘ Γ) :
    ∃ K₁ K₂ : Multiset Atom, K = K₁ + K₂ ∧ B.Supports K₁ φ ∧ B.SupportsMultiset K₂ Γ := by
  induction h generalizing φ Γ with
  | empty => exact False.elim (Multiset.cons_ne_zero hΔ.symm)
  | @cons L₁ L₂ ψ Δ' hψ hΔ' ih =>
    by_cases hφψ : ψ = φ
    · subst hφψ
      have hΓ : Δ' = Γ := (Multiset.cons_inj_right ψ).mp hΔ
      subst hΓ
      exact ⟨L₁, L₂, rfl, hψ, hΔ'⟩
    · have hφmem : φ ∈ ψ ::ₘ Δ' := hΔ ▸ Multiset.mem_cons_self φ Γ
      have hφΔ' : φ ∈ Δ' := (Multiset.mem_cons.mp hφmem).resolve_left (Ne.symm hφψ)
      rcases Multiset.exists_cons_of_mem hφΔ' with ⟨Δ'', hΔ''⟩
      rcases ih hΔ'' with ⟨M₁, M₂, rfl, hM₁, hM₂⟩
      have hΓeq : ψ ::ₘ Δ'' = Γ := by
        apply (Multiset.cons_inj_right φ).mp
        rw [Multiset.cons_swap, ← hΔ'', hΔ]
      subst hΓeq
      refine ⟨M₁, L₁ + M₂, ?_, hM₁, .cons hψ hM₂⟩
      ac_rfl

@[simp, grind =]
theorem supportsMultiset_cons_iff (B : Base At Atom) (K : Multiset Atom)
    (φ : Formula Atom) (Γ : Multiset (Formula Atom)) :
    B.SupportsMultiset K (φ ::ₘ Γ) ↔
      ∃ K₁ K₂ : Multiset Atom, K = K₁ + K₂ ∧ B.Supports K₁ φ ∧ B.SupportsMultiset K₂ Γ := by
  constructor
  · intro h
    exact h.exists_of_eq_cons rfl
  · rintro ⟨K₁, K₂, rfl, hφ, hΓ⟩
    exact .cons hφ hΓ

@[simp, grind =]
theorem supportsMultiset_singleton_iff (B : Base At Atom) (K : Multiset Atom) (φ : Formula Atom) :
    B.SupportsMultiset K {φ} ↔ B.Supports K φ := by
  rw [← Multiset.cons_zero, supportsMultiset_cons_iff]
  constructor
  · rintro ⟨K₁, K₂, rfl, hφ, h0⟩
    rw [supportsMultiset_zero_iff] at h0
    subst h0
    simpa using hφ
  · intro hφ
    exact ⟨K, 0, by simp, hφ, .empty⟩

theorem supportsMultiset_pair_iff (B : Base At Atom) (K : Multiset Atom)
    (φ ψ : Formula Atom) :
    B.SupportsMultiset K (φ ::ₘ {ψ}) ↔
      ∃ K₁ K₂ : Multiset Atom, K = K₁ + K₂ ∧ B.Supports K₁ φ ∧ B.Supports K₂ ψ := by
  rw [B.supportsMultiset_cons_iff]
  simp only [supportsMultiset_singleton_iff]

theorem SupportsMultiset.add {B : Base At Atom} {K₁ K₂ : Multiset Atom}
    {Γ₁ Γ₂ : Multiset (Formula Atom)}
    (h1 : B.SupportsMultiset K₁ Γ₁) (h2 : B.SupportsMultiset K₂ Γ₂) :
    B.SupportsMultiset (K₁ + K₂) (Γ₁ + Γ₂) := by
  induction h1 with
  | empty => simpa using h2
  | @cons L₁ L₂ φ Γ hφ _ ih =>
    rw [add_assoc, Multiset.cons_add]
    exact .cons hφ ih

theorem supportsMultiset_add_iff (B : Base At Atom) (K : Multiset Atom)
    (Γ₁ Γ₂ : Multiset (Formula Atom)) :
    B.SupportsMultiset K (Γ₁ + Γ₂) ↔
      ∃ K₁ K₂ : Multiset Atom,
        K = K₁ + K₂ ∧ B.SupportsMultiset K₁ Γ₁ ∧ B.SupportsMultiset K₂ Γ₂ := by
  induction Γ₁ using Multiset.induction_on generalizing K with
  | empty =>
    simp
  | cons φ Γ₁ ih =>
    rw [Multiset.cons_add, supportsMultiset_cons_iff]
    constructor
    · rintro ⟨L₁, L₂, rfl, hφ, hrest⟩
      rw [ih] at hrest
      rcases hrest with ⟨M₁, M₂, rfl, hΓ₁, hΓ₂⟩
      refine ⟨L₁ + M₁, M₂, by ac_rfl, .cons hφ hΓ₁, hΓ₂⟩
    · rintro ⟨K₁, K₂, rfl, h1, h2⟩
      rw [supportsMultiset_cons_iff] at h1
      rcases h1 with ⟨L₁, M₁, rfl, hφ, hΓ₁⟩
      refine ⟨L₁, M₁ + K₂, by ac_rfl, hφ, (ih _).mpr ⟨M₁, K₂, rfl, hΓ₁, h2⟩⟩

/-- Inference support `Γ ⊩_B^L φ` (`B.ContextSupports Γ L φ`): for all extensions `C ⊇ B` and
all `K` supporting `Γ` in `C`, `C` supports `φ` relative to `L + K`. -/
@[expose]
def ContextSupports (B : Base At Atom) (Γ : Multiset (Formula Atom))
    (L : Multiset Atom) (φ : Formula Atom) : Prop :=
  ∀ C : Base At Atom, B.IsExtension C →
    ∀ K : Multiset Atom, C.SupportsMultiset K Γ → C.Supports (L + K) φ

/-- Definitional unfolding of `Base.ContextSupports`. -/
theorem contextSupports_def (B : Base At Atom) (Γ : Multiset (Formula Atom))
    (L : Multiset Atom) (φ : Formula Atom) :
    B.ContextSupports Γ L φ ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K : Multiset Atom, C.SupportsMultiset K Γ → C.Supports (L + K) φ
    := by rfl

@[simp, grind =]
theorem contextSupports_singleton_iff (B : Base At Atom) (ψ : Formula Atom)
    (L : Multiset Atom) (φ : Formula Atom) :
    B.ContextSupports {ψ} L φ ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K : Multiset Atom, C.Supports K ψ → C.Supports (L + K) φ := by
  simp [B.contextSupports_def]

@[simp, grind =]
theorem contextSupports_pair_iff (B : Base At Atom) (ψ₁ ψ₂ : Formula Atom)
    (L : Multiset Atom) (φ : Formula Atom) :
    B.ContextSupports (ψ₁ ::ₘ {ψ₂}) L φ ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K₁ K₂ : Multiset Atom,
          C.Supports K₁ ψ₁ → C.Supports K₂ ψ₂ → C.Supports (L + K₁ + K₂) φ := by
  simp only [ContextSupports, supportsMultiset_pair_iff]
  constructor
  · intro h C hBC K₁ K₂ h1 h2
    have h0 := h C hBC (K₁ + K₂) ⟨K₁, K₂, rfl, h1, h2⟩
    rwa [← add_assoc] at h0
  · rintro h C hBC _ ⟨K₁, K₂, rfl, h1, h2⟩
    rw [← add_assoc]
    exact h C hBC K₁ K₂ h1 h2

/-- Negation support clause `(^\bot)`: `⊩_B^L φ^\bot ↔ φ ⊩_B^L ⊥`. -/
@[simp, grind =]
theorem supports_perp_iff (B : Base At Atom) (L : Multiset Atom) (φ : Formula Atom) :
    B.Supports L φ.perp ↔ B.ContextSupports {φ} L .bot := by
  simp [Supports, B.contextSupports_def]

/-- Tensor support clause `(⊗)`:
`⊩_B^L φ ⊗ ψ ↔ ∀ C ⊇ B, ∀ K, (φ, ψ ⊩_C^K ⊥) → ⊩_C^{L, K} ⊥`. -/
theorem supports_tensor_iff (B : Base At Atom) (L : Multiset Atom) (φ ψ : Formula Atom) :
    B.Supports L (φ.tensor ψ) ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K : Multiset Atom,
          C.ContextSupports (φ ::ₘ {ψ}) K .bot → C.Supports (L + K) .bot := by
  let _ := B.rules
  simp only [Supports, contextSupports_pair_iff]

/-- Multiplicative unit support clause `(1)`:
`⊩_B^L 1 ↔ ∀ C ⊇ B, ∀ K, ⊩_C^K ⊥ → ⊩_C^{L, K} ⊥`. -/
theorem supports_one_iff (B : Base At Atom) (L : Multiset Atom) :
    B.Supports L .one ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K : Multiset Atom, C.Supports K .bot → C.Supports (L + K) .bot
    := by rfl

/-- Par support clause `(⅋)`:
`⊩_B^L φ ⅋ ψ ↔ ∀ C ⊇ B, ∀ K M, (φ ⊩_C^K ⊥) → (ψ ⊩_C^M ⊥) → ⊩_C^{L, K, M} ⊥`. -/
theorem supports_parr_iff (B : Base At Atom) (L : Multiset Atom) (φ ψ : Formula Atom) :
    B.Supports L (φ.parr ψ) ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K M : Multiset Atom,
          C.ContextSupports {φ} K .bot →
          C.ContextSupports {ψ} M .bot →
          C.Supports (L + K + M) .bot := by
  let _ := B.rules
  simp only [Supports, contextSupports_singleton_iff]

/-- Additive conjunction support clause `(&)`: `⊩_B^L φ & ψ ↔ ⊩_B^L φ ∧ ⊩_B^L ψ`. -/
@[simp, grind =]
theorem supports_withOp_iff (B : Base At Atom) (L : Multiset Atom) (φ ψ : Formula Atom) :
    B.Supports L (φ.withOp ψ) ↔ B.Supports L φ ∧ B.Supports L ψ
    := by rfl

/-- Additive disjunction support clause `(⊕)`:
`⊩_B^L φ ⊕ ψ ↔ ∀ C ⊇ B, ∀ K, (φ ⊩_C^K ⊥) → (ψ ⊩_C^K ⊥) → ⊩_C^{L, K} ⊥`. -/
theorem supports_oplus_iff (B : Base At Atom) (L : Multiset Atom) (φ ψ : Formula Atom) :
    B.Supports L (φ.oplus ψ) ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K : Multiset Atom,
          C.ContextSupports {φ} K .bot →
          C.ContextSupports {ψ} K .bot →
          C.Supports (L + K) .bot := by
  let _ := B.rules
  simp only [Supports, contextSupports_singleton_iff]

/-- Additive truth support clause `(⊤)`: `⊩_B^L ⊤` holds unconditionally. -/
@[simp]
theorem supports_top (B : Base At Atom) (L : Multiset Atom) : B.Supports L .top := by
  let _ := B.rules
  trivial

/-- Additive falsity support clause `(0)`: `⊩_B^L 0 ↔ ∀ K, ⊩_B^{L, K} ⊥`. -/
theorem supports_zero_iff (B : Base At Atom) (L : Multiset Atom) :
    B.Supports L .zero ↔ ∀ K : Multiset Atom, B.Supports (L + K) .bot
    := by rfl

/-- Exponential bang support clause `(!)`:
`⊩_B^L !φ ↔ ∀ C ⊇ B, ∀ K, (∀ D ⊇ C, ∀ S structural in B, ⊩_D^S φ → ⊩_D^{S, K} ⊥) → ⊩_C^{L, K} ⊥`. -/
theorem supports_bang_iff (B : Base At Atom) (L : Multiset Atom) (φ : Formula Atom) :
    B.Supports L φ.bang ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ K : Multiset Atom,
          (∀ D : Base At Atom, C.IsExtension D →
            ∀ S : Multiset Atom, B.IsStructuralMultiset S →
              D.Supports S φ → D.Supports (S + K) .bot) →
          C.Supports (L + K) .bot
    := by rfl

/-- Exponential quest support clause `(?)`:
`⊩_B^L ?φ ↔ ∀ C ⊇ B, ∀ S structural in B, (φ ⊩_C^S ⊥) → ⊩_C^{S, L} ⊥`. -/
theorem supports_quest_iff (B : Base At Atom) (L : Multiset Atom) (φ : Formula Atom) :
    B.Supports L φ.quest ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ S : Multiset Atom, B.IsStructuralMultiset S →
          C.ContextSupports {φ} S .bot →
          C.Supports (S + L) .bot := by
  let _ := B.rules
  simp only [Supports, contextSupports_singleton_iff]

/-! ### Monotonicity, Promotion, Validity, and Intersupport -/

/-- Monotonicity of single-formula support `⊩_B^L φ` with respect to base extensions `C ⊇ B`. -/
theorem Supports.mono {B C : Base At Atom} (hBC : B.IsExtension C)
    {L : Multiset Atom} {φ : Formula Atom} (h : B.Supports L φ) : C.Supports L φ := by
  induction φ generalizing B C L with
  | atom p =>
    intro D hCD K hK
    exact h D (hBC.trans hCD) K hK
  | bot =>
    intro D hCD K hK
    exact h D (hBC.trans hCD) K hK
  | perp α _ =>
    intro D hCD K hK
    exact h D (hBC.trans hCD) K hK
  | tensor α β _ _ =>
    intro D hCD K hK
    exact h D (hBC.trans hCD) K hK
  | one =>
    intro D hCD K hK
    exact h D (hBC.trans hCD) K hK
  | parr α β _ _ =>
    intro D hCD K M hK hM
    exact h D (hBC.trans hCD) K M hK hM
  | withOp α β ihα ihβ =>
    exact ⟨ihα hBC h.1, ihβ hBC h.2⟩
  | oplus α β _ _ =>
    intro D hCD K hK hM
    exact h D (hBC.trans hCD) K hK hM
  | top => trivial
  | zero =>
    intro K
    rw [supportsBot_iff]
    have hB : B.Derives (L + K) B.bot := (B.supportsBot_iff (L + K)).mp (h K)
    exact hBC.bot_eq.symm ▸ hB.mono hBC
  | bang α _ =>
    intro D hCD K hK
    refine h D (hBC.trans hCD) K (fun E hDE S hSB ↦ ?_)
    exact hK E hDE S ((hBC.isStructuralMultiset_iff S).mpr hSB)
  | quest α _ =>
    intro D hCD S hSC hS
    exact h D (hBC.trans hCD) S ((hBC.isStructuralMultiset_iff S).mp hSC) hS

/-- Monotonicity of multiset support `⊩_B^K Γ` with respect to base extensions `C ⊇ B`. -/
theorem SupportsMultiset.mono {B C : Base At Atom} (hBC : B.IsExtension C)
    {K : Multiset Atom} {Γ : Multiset (Formula Atom)} (h : B.SupportsMultiset K Γ) :
    C.SupportsMultiset K Γ := by
  induction h with
  | empty => exact .empty
  | cons hφ _ ih => exact .cons (hφ.mono hBC) ih

/-- Monotonicity of inference support `Γ ⊩_B^L φ` with respect to base extensions `C ⊇ B`. -/
theorem ContextSupports.mono {B C : Base At Atom} (hBC : B.IsExtension C)
    {Γ : Multiset (Formula Atom)} {L : Multiset Atom} {φ : Formula Atom}
    (h : B.ContextSupports Γ L φ) : C.ContextSupports Γ L φ :=
  fun D hCD K hK ↦ h D (hBC.trans hCD) K hK

/-- Empty-context inference support `∅ ⊩_B^L φ` is equivalent to `⊩_B^L φ`. -/
@[simp, grind =]
theorem contextSupports_zero_iff (B : Base At Atom) (L : Multiset Atom) (φ : Formula Atom) :
    B.ContextSupports 0 L φ ↔ B.Supports L φ := by
  constructor
  · intro h
    simpa using h B B.isExtension_refl 0 .empty
  · intro h C hBC K hK
    rw [supportsMultiset_zero_iff] at hK
    subst hK
    simpa using h.mono hBC

/-- Reflexivity of inference support: `φ ⊩_B^∅ φ`. -/
theorem contextSupports_self (B : Base At Atom) (φ : Formula Atom) :
    B.ContextSupports {φ} 0 φ := by
  rw [B.contextSupports_singleton_iff]
  intro C _ K hK
  simpa using hK

/-- Transitivity (cut) for single-formula inference support: if `φ ⊩_B^L ψ` and `ψ ⊩_B^M χ`,
then `φ ⊩_B^{L + M} χ`. -/
theorem ContextSupports.trans_singleton {B : Base At Atom} {φ ψ χ : Formula Atom}
    {L M : Multiset Atom}
    (h1 : B.ContextSupports {φ} L ψ) (h2 : B.ContextSupports {ψ} M χ) :
    B.ContextSupports {φ} (M + L) χ := by
  rw [contextSupports_singleton_iff] at h1 h2 ⊢
  intro C hBC K hK
  rw [add_assoc]
  exact h2 C hBC (L + K) (h1 C hBC K hK)

/-- Applying `φ ⊩_B^M ψ` to `⊩_B^L φ` yields `⊩_B^{M + L} ψ`. -/
theorem Supports.apply_contextSupports {B : Base At Atom} {φ ψ : Formula Atom}
    {L M : Multiset Atom}
    (hφ : B.Supports L φ) (hφψ : B.ContextSupports {φ} M ψ) :
    B.Supports (M + L) ψ := by
  rw [contextSupports_singleton_iff] at hφψ
  exact hφψ B B.isExtension_refl L hφ

/-- Support respects multiset addition: `φ, φ^\bot ⊩_B^∅ ⊥` holds for every formula `φ`. -/
theorem contextSupports_pair_perp_bot (B : Base At Atom) (φ : Formula Atom) :
    B.ContextSupports (φ ::ₘ {φ.perp}) 0 .bot := by
  rw [contextSupports_pair_iff]
  intro C _ K₁ K₂ h1 h2
  rw [supports_perp_iff, contextSupports_singleton_iff] at h2
  have hbot := h2 C C.isExtension_refl K₁ h1
  rwa [zero_add, add_comm]

/-- An inference from `Γ` to `φ` is *valid in `B`* if `Γ ⊩_B^∅ φ`. -/
@[expose]
def IsValidInBase (B : Base At Atom) (Γ : Multiset (Formula Atom)) (φ : Formula Atom) : Prop :=
  B.ContextSupports Γ 0 φ

/-- Definitional unfolding of `Base.IsValidInBase`. -/
theorem isValidInBase_def (B : Base At Atom) (Γ : Multiset (Formula Atom)) (φ : Formula Atom) :
    B.IsValidInBase Γ φ ↔ B.ContextSupports Γ 0 φ := by rfl

end Base

/-- Universal validity of an inference: `(Γ.map B.interpFormula) ⊩_B^∅ (B.interpFormula φ)` for
every base `B` over every atom type `Atom : Type u`. -/
@[expose]
def IsValidInference {At : Type u} (Γ : Multiset (Formula At)) (φ : Formula At) : Prop :=
  ∀ (Atom : Type u) (B : Base At Atom),
    B.IsValidInBase (Γ.map B.interpFormula) (B.interpFormula φ)

/-- Universal validity over bases with atom carrier `At` and identity valuation `♭ = id`. -/
@[expose]
def IsValidOnSameAtoms {At : Type u} (Γ : Multiset (Formula At)) (φ : Formula At) : Prop :=
  ∀ B : Base At At, B.val = id → B.ContextSupports Γ 0 φ

namespace Base

variable {At : Type u} {Atom : Type v} (B : Base At Atom)

/-- Two formulas `φ` and `ψ` are *intersupported in `B`* (`φ ⊣⊢_B ψ`) if `φ ⊩_B^∅ ψ` and
`ψ ⊩_B^∅ φ`. -/
@[expose]
def Intersupported (φ ψ : Formula Atom) : Prop :=
  B.ContextSupports {φ} 0 ψ ∧ B.ContextSupports {ψ} 0 φ

/-- Characterization of intersupport: `φ ⊣⊢_B ψ` iff `⊩_C^L φ ↔ ⊩_C^L ψ` for all `C ⊇ B` and `L`. -/
theorem intersupported_iff (φ ψ : Formula Atom) :
    B.Intersupported φ ψ ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ L : Multiset Atom, C.Supports L φ ↔ C.Supports L ψ := by
  simp only [Intersupported, contextSupports_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩ C hBC L
    exact ⟨fun hL ↦ by simpa using h1 C hBC L hL, fun hL ↦ by simpa using h2 C hBC L hL⟩
  · intro h
    refine ⟨fun C hBC L hL ↦ ?_, fun C hBC L hL ↦ ?_⟩
    · simpa using (h C hBC L).mp hL
    · simpa using (h C hBC L).mpr hL

theorem Intersupported.refl (φ : Formula Atom) : B.Intersupported φ φ :=
  (B.intersupported_iff φ φ).mpr (fun _ _ _ ↦ Iff.rfl)

theorem Intersupported.symm {B : Base At Atom} {φ ψ : Formula Atom}
    (h : B.Intersupported φ ψ) : B.Intersupported ψ φ :=
  ⟨h.2, h.1⟩

theorem Intersupported.trans {B : Base At Atom} {φ ψ χ : Formula Atom}
    (h1 : B.Intersupported φ ψ) (h2 : B.Intersupported ψ χ) : B.Intersupported φ χ := by
  rw [intersupported_iff] at h1 h2 ⊢
  exact fun C hBC L ↦ (h1 C hBC L).trans (h2 C hBC L)

/-- Promotion on structural contexts: if `S` is structural in `B`, then `⊩_B^S φ` implies
`⊩_B^S !φ`. -/
theorem supports_bang_of_isStructuralMultiset {S : Multiset Atom} {φ : Formula Atom}
    (hS : B.IsStructuralMultiset S) (hφ : B.Supports S φ) : B.Supports S φ.bang := by
  rw [supports_bang_iff]
  intro C hBC M hD
  exact hD C C.isExtension_refl S hS (hφ.mono hBC)

/-! ### Structural Lemmas for Exponentials, RAA, and Generic Eliminations -/

/-- Negated-bang characterization: `⊩_B^L (!φ)^\bot` if and only if for all `C ⊇ B` and all `S`
structural in `B`, `⊩_C^S φ` implies `⊩_C^{S, L} ⊥`. -/
theorem supports_perp_bang_iff (L : Multiset Atom) (φ : Formula Atom) :
    B.Supports L φ.bang.perp ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ S : Multiset Atom, B.IsStructuralMultiset S →
          C.Supports S φ → C.Supports (S + L) .bot := by
  rw [supports_perp_iff, contextSupports_singleton_iff]
  constructor
  · intro h C hBC S hS hφ
    have hSC : C.IsStructuralMultiset S := (hBC.isStructuralMultiset_iff S).mpr hS
    have hbang : C.Supports S φ.bang := C.supports_bang_of_isStructuralMultiset hSC hφ
    have hbot := h C hBC S hbang
    rwa [add_comm]
  · intro h X hBX K hbang
    rw [supports_bang_iff] at hbang
    have hX := hbang X X.isExtension_refl L (fun D hXD S hSX hφ ↦ by
      have hSB : B.IsStructuralMultiset S := (hBX.isStructuralMultiset_iff S).mp hSX
      exact h D (hBX.trans hXD) S hSB hφ)
    rwa [add_comm]

/-- Contextual negated-bang characterization: `Γ ⊩_B^L (!φ)^\bot` if and only if for all `C ⊇ B`
and all `S` structural in `B`, `⊩_C^S φ` implies `Γ ⊩_C^{S, L} ⊥`. -/
theorem contextSupports_bang_perp_bang_iff (Γ : Multiset (Formula Atom))
    (L : Multiset Atom) (φ : Formula Atom) :
    B.ContextSupports Γ L φ.bang.perp ↔
      ∀ C : Base At Atom, B.IsExtension C →
        ∀ S : Multiset Atom, B.IsStructuralMultiset S →
          C.Supports S φ → C.ContextSupports Γ (S + L) .bot := by
  constructor
  · intro h C hBC S hS hφ D hCD K hK
    have h1 : D.Supports (L + K) φ.bang.perp := h D (hBC.trans hCD) K hK
    rw [supports_perp_bang_iff] at h1
    have hSD : D.IsStructuralMultiset S :=
      ((hBC.trans hCD).isStructuralMultiset_iff S).mpr hS
    have hbot := h1 D D.isExtension_refl S hSD (hφ.mono hCD)
    rwa [← add_assoc] at hbot
  · intro h C hBC K hK
    rw [supports_perp_bang_iff]
    intro D hCD S hSC hφ
    have hSB : B.IsStructuralMultiset S := (hBC.isStructuralMultiset_iff S).mp hSC
    have hctx := h D (hBC.trans hCD) S hSB hφ
    have hbot := hctx D D.isExtension_refl K (hK.mono hCD)
    rwa [add_assoc] at hbot

/-- Semantic reductio ad absurdum: if `φ^\bot ⊩_B^L ⊥`, then `⊩_B^L φ`. -/
theorem supports_of_perp_contextSupports_bot {L : Multiset Atom} {φ : Formula Atom}
    (h : B.ContextSupports {φ.perp} L .bot) : B.Supports L φ := by
  induction φ generalizing B L with
  | atom p =>
    rw [supports_atom_iff]
    intro C hBC K hpK
    have hKperp : C.Supports K (Formula.atom p).perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D hCD M hMp
      rw [supports_bot_iff]
      have hpKD : D.Derives (p ::ₘ K) D.bot := hCD.bot_eq.symm ▸ hpK.mono hCD
      have hMK : D.Derives (M + K) D.bot := hMp D D.isExtension_refl K hpKD
      rwa [add_comm]
    have hLK : C.Supports (L + K) .bot := by
      rw [contextSupports_singleton_iff] at h
      exact h C hBC K hKperp
    exact (C.supports_bot_iff (L + K)).mp hLK
  | bot =>
    rw [supports_bot_iff]
    have hbotperp : B.Supports 0 Formula.bot.perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro C _ K hK
      simpa using hK
    rw [contextSupports_singleton_iff] at h
    have hL : B.Supports (L + 0) .bot := h B B.isExtension_refl 0 hbotperp
    simpa using (B.supports_bot_iff L).mp (by simpa using hL)
  | perp α _ =>
    rw [supports_perp_iff, contextSupports_singleton_iff]
    intro C hBC K hKα
    have hKperpperp : C.Supports K α.perp.perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D hCD M hMαperp
      rw [supports_perp_iff, contextSupports_singleton_iff] at hMαperp
      have hMK := hMαperp D D.isExtension_refl K (hKα.mono hCD)
      rwa [add_comm]
    rw [contextSupports_singleton_iff] at h
    exact h C hBC K hKperpperp
  | tensor α β _ _ =>
    rw [supports_tensor_iff]
    intro C hBC K hαβK
    have hKperp : C.Supports K (α.tensor β).perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D hCD M hMαβ
      rw [supports_tensor_iff] at hMαβ
      have hMK := hMαβ D D.isExtension_refl K (hαβK.mono hCD)
      rwa [add_comm]
    rw [contextSupports_singleton_iff] at h
    exact h C hBC K hKperp
  | one =>
    rw [supports_one_iff]
    intro C hBC K hKbot
    have hKperp : C.Supports K Formula.one.perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D hCD M hMone
      rw [supports_one_iff] at hMone
      have hMK := hMone D D.isExtension_refl K (hKbot.mono hCD)
      rwa [add_comm]
    rw [contextSupports_singleton_iff] at h
    exact h C hBC K hKperp
  | parr α β _ _ =>
    rw [supports_parr_iff]
    intro C hBC K M hαK hβM
    have hKMperp : C.Supports (K + M) (α.parr β).perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D hCD N hNparr
      rw [supports_parr_iff] at hNparr
      have hNKM := hNparr D D.isExtension_refl K M (hαK.mono hCD) (hβM.mono hCD)
      have heq : K + M + N = N + K + M := by ac_rfl
      rwa [heq]
    rw [contextSupports_singleton_iff] at h
    have hLKM := h C hBC (K + M) hKMperp
    rwa [← add_assoc] at hLKM
  | withOp α β ihα ihβ =>
    rw [supports_withOp_iff]
    refine ⟨ihα B ?_, ihβ B ?_⟩
    · rw [contextSupports_singleton_iff] at h ⊢
      intro C hBC K hKαperp
      have hKwithperp : C.Supports K (α.withOp β).perp := by
        rw [supports_perp_iff, contextSupports_singleton_iff]
        intro D hCD M hMwith
        rw [supports_perp_iff, contextSupports_singleton_iff] at hKαperp
        exact hKαperp D hCD M hMwith.1
      exact h C hBC K hKwithperp
    · rw [contextSupports_singleton_iff] at h ⊢
      intro C hBC K hKβperp
      have hKwithperp : C.Supports K (α.withOp β).perp := by
        rw [supports_perp_iff, contextSupports_singleton_iff]
        intro D hCD M hMwith
        rw [supports_perp_iff, contextSupports_singleton_iff] at hKβperp
        exact hKβperp D hCD M hMwith.2
      exact h C hBC K hKwithperp
  | oplus α β _ _ =>
    rw [supports_oplus_iff]
    intro C hBC K hαK hβK
    have hKperp : C.Supports K (α.oplus β).perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D hCD M hMoplus
      rw [supports_oplus_iff] at hMoplus
      have hMK := hMoplus D D.isExtension_refl K (hαK.mono hCD) (hβK.mono hCD)
      rwa [add_comm]
    rw [contextSupports_singleton_iff] at h
    exact h C hBC K hKperp
  | top => trivial
  | zero =>
    rw [supports_zero_iff]
    intro K
    have hKperp : B.Supports K Formula.zero.perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D _ M hMzero
      rw [supports_zero_iff] at hMzero
      have hMK := hMzero K
      rwa [add_comm]
    rw [contextSupports_singleton_iff] at h
    exact h B B.isExtension_refl K hKperp
  | bang α _ =>
    rw [supports_bang_iff]
    intro C hBC K hD
    have hKperp : C.Supports K α.bang.perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro X hCX M hMbang
      rw [supports_bang_iff] at hMbang
      have hMK := hMbang X X.isExtension_refl K (fun E hXE S hSX hSα ↦ by
        have hSB : B.IsStructuralMultiset S :=
          ((hBC.trans hCX).isStructuralMultiset_iff S).mp hSX
        exact hD E (hCX.trans hXE) S hSB hSα)
      rwa [add_comm]
    rw [contextSupports_singleton_iff] at h
    exact h C hBC K hKperp
  | quest α _ =>
    rw [supports_quest_iff]
    intro C hBC S hSB hαS
    have hSperp : C.Supports S α.quest.perp := by
      rw [supports_perp_iff, contextSupports_singleton_iff]
      intro D hCD K hKquest
      rw [supports_quest_iff] at hKquest
      have hSD : D.IsStructuralMultiset S :=
        ((hBC.trans hCD).isStructuralMultiset_iff S).mpr hSB
      exact hKquest D D.isExtension_refl S hSD (hαS.mono hCD)
    rw [contextSupports_singleton_iff] at h
    have hLS := h C hBC S hSperp
    rwa [add_comm]

/-- Generic tensor elimination: if `⊩_B^L φ ⊗ ψ` and `φ, ψ ⊩_B^K χ`, then `⊩_B^{L, K} χ`. -/
theorem supports_of_supports_tensor {L K : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.Supports L (φ.tensor ψ)) (h2 : B.ContextSupports (φ ::ₘ {ψ}) K χ) :
    B.Supports (L + K) χ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC M hMχperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hMχperp
  have hαβ : C.ContextSupports (φ ::ₘ {ψ}) (K + M) .bot := by
    rw [contextSupports_pair_iff]
    intro D hCD N P hNφ hPψ
    rw [contextSupports_pair_iff] at h2
    have hχ : D.Supports (K + N + P) χ := h2 D (hBC.trans hCD) N P hNφ hPψ
    have hbot := hMχperp D hCD (K + N + P) hχ
    have heq : K + M + N + P = M + (K + N + P) := by ac_rfl
    rwa [heq]
  rw [supports_tensor_iff] at h1
  have hLKM := h1 C hBC (K + M) hαβ
  rwa [← add_assoc] at hLKM

/-- Generic linear-implication elimination: if `⊩_B^L φ ⊸ ψ` (`φ^\bot ⅋ ψ`), `⊩_B^K φ`, and
`ψ ⊩_B^M χ`, then `⊩_B^{L, K, M} χ`. -/
theorem supports_of_supports_lolli {L K M : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.Supports L (φ.lolli ψ)) (h2 : B.Supports K φ)
    (h3 : B.ContextSupports {ψ} M χ) :
    B.Supports (L + K + M) χ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC N hNχperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hNχperp
  have hφperp : C.ContextSupports {φ.perp} K .bot := by
    rw [contextSupports_singleton_iff]
    intro D hCD P hPφperp
    rw [supports_perp_iff, contextSupports_singleton_iff] at hPφperp
    have hbot := hPφperp D D.isExtension_refl K (h2.mono (hBC.trans hCD))
    rwa [add_comm]
  have hψbot : C.ContextSupports {ψ} (M + N) .bot := by
    rw [contextSupports_singleton_iff] at h3 ⊢
    intro D hCD P hPψ
    have hχ : D.Supports (M + P) χ := h3 D (hBC.trans hCD) P hPψ
    have hbot := hNχperp D hCD (M + P) hχ
    have heq : M + N + P = N + (M + P) := by ac_rfl
    rwa [heq]
  rw [Formula.lolli_def, supports_parr_iff] at h1
  have hbot := h1 C hBC K (M + N) hφperp hψbot
  have heq : L + K + M + N = L + K + (M + N) := by ac_rfl
  rwa [heq]

/-- General par elimination: if `⊩_B^L φ ⅋ ψ`, `φ ⊩_B^K ⊥`, and `ψ ⊩_B^M χ`, then
`⊩_B^{L, K, M} χ`. -/
theorem supports_of_supports_parr {L K M : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.Supports L (φ.parr ψ)) (h2 : B.ContextSupports {φ} K .bot)
    (h3 : B.ContextSupports {ψ} M χ) :
    B.Supports (L + K + M) χ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC N hNχperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hNχperp
  have hψbot : C.ContextSupports {ψ} (M + N) .bot := by
    rw [contextSupports_singleton_iff] at h3 ⊢
    intro D hCD P hPψ
    have hχ : D.Supports (M + P) χ := h3 D (hBC.trans hCD) P hPψ
    have hbot := hNχperp D hCD (M + P) hχ
    have heq : M + N + P = N + (M + P) := by ac_rfl
    rwa [heq]
  rw [supports_parr_iff] at h1
  have hbot := h1 C hBC K (M + N) (h2.mono hBC) hψbot
  have heq : L + K + M + N = L + K + (M + N) := by ac_rfl
  rwa [heq]

/-- Generic unit elimination: if `⊩_B^L 1` and `⊩_B^K χ`, then `⊩_B^{L, K} χ`. -/
theorem supports_of_supports_one {L K : Multiset Atom} {χ : Formula Atom}
    (h1 : B.Supports L .one) (h2 : B.Supports K χ) : B.Supports (L + K) χ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC M hMχperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hMχperp
  have hKMbot : C.Supports (K + M) .bot := by
    have hMK := hMχperp C C.isExtension_refl K (h2.mono hBC)
    rwa [add_comm]
  rw [supports_one_iff] at h1
  have hLKM := h1 C hBC (K + M) hKMbot
  rwa [← add_assoc] at hLKM

/-- Generic plus elimination: if `⊩_B^L φ ⊕ ψ`, `φ ⊩_B^K χ`, and `ψ ⊩_B^K χ`, then
`⊩_B^{L, K} χ`. -/
theorem supports_of_supports_oplus {L K : Multiset Atom} {φ ψ χ : Formula Atom}
    (h1 : B.Supports L (φ.oplus ψ)) (h2 : B.ContextSupports {φ} K χ)
    (h3 : B.ContextSupports {ψ} K χ) :
    B.Supports (L + K) χ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC M hMχperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hMχperp
  have hφbot : C.ContextSupports {φ} (K + M) .bot := by
    rw [contextSupports_singleton_iff] at h2 ⊢
    intro D hCD N hNφ
    have hχ : D.Supports (K + N) χ := h2 D (hBC.trans hCD) N hNφ
    have hbot := hMχperp D hCD (K + N) hχ
    have heq : K + M + N = M + (K + N) := by ac_rfl
    rwa [heq]
  have hψbot : C.ContextSupports {ψ} (K + M) .bot := by
    rw [contextSupports_singleton_iff] at h3 ⊢
    intro D hCD N hNψ
    have hχ : D.Supports (K + N) χ := h3 D (hBC.trans hCD) N hNψ
    have hbot := hMχperp D hCD (K + N) hχ
    have heq : K + M + N = M + (K + N) := by ac_rfl
    rwa [heq]
  rw [supports_oplus_iff] at h1
  have hLKM := h1 C hBC (K + M) hφbot hψbot
  rwa [← add_assoc] at hLKM

/-- Generic zero elimination: if `⊩_B^L 0`, then `⊩_B^{L, K} χ`. -/
theorem supports_of_supports_zero {L K : Multiset Atom} {χ : Formula Atom}
    (h1 : B.Supports L .zero) : B.Supports (L + K) χ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC M _
  have h1C : C.Supports L .zero := h1.mono hBC
  rw [supports_zero_iff] at h1C
  have hLKM := h1C (K + M)
  rwa [← add_assoc] at hLKM

/-! ### Atomic Substitution, Structural Weakening/Contraction, and Context Shifting -/

/-- Substituting an atomic support `⊩_B^M p` into `⊩_B^{p, L} φ` yields `⊩_B^{M, L} φ`. -/
theorem Supports.cut_atom {B : Base At Atom} {M L : Multiset Atom} {p : Atom} {φ : Formula Atom}
    (hM : B.Supports M (.atom p)) (hφ : B.Supports (p ::ₘ L) φ) :
    B.Supports (M + L) φ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC K hKφperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hKφperp
  have hbot : C.Supports (K + (p ::ₘ L)) .bot :=
    hKφperp C C.isExtension_refl (p ::ₘ L) (hφ.mono hBC)
  rw [supports_bot_iff] at hbot ⊢
  have hbot' : C.Derives (p ::ₘ (L + K)) C.bot := by
    have heq : p ::ₘ (L + K) = K + (p ::ₘ L) := by
      simp only [← Multiset.singleton_add]
      ac_rfl
    rwa [heq]
  have hMLK : C.Derives (M + (L + K)) C.bot := hM C hBC (L + K) hbot'
  rwa [← add_assoc] at hMLK

/-- Every atomic multiset `K` supports its formula-multiset image `K.map Formula.atom`. -/
theorem supportsMultiset_map_atom (B : Base At Atom) (K : Multiset Atom) :
    B.SupportsMultiset K (K.map Formula.atom) := by
  induction K using Multiset.induction_on with
  | empty => exact .empty
  | cons p K ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add]
    exact .cons (B.supports_singleton_atom p) ih

/-- If `⊩_B^M (K.map Formula.atom)` and `⊩_B^{K + L} φ`, then `⊩_B^{M + L} φ`. -/
theorem Supports.cut_supportsMultiset_atoms {B : Base At Atom} {K M L : Multiset Atom}
    {φ : Formula Atom}
    (hMK : B.SupportsMultiset M (K.map Formula.atom)) (hφ : B.Supports (K + L) φ) :
    B.Supports (M + L) φ := by
  induction K using Multiset.induction_on generalizing M L with
  | empty =>
    rw [Multiset.map_zero, supportsMultiset_zero_iff] at hMK
    subst hMK
    simpa using hφ
  | cons p K ih =>
    rw [Multiset.map_cons, supportsMultiset_cons_iff] at hMK
    rcases hMK with ⟨M₁, M₂, rfl, hM₁, hM₂⟩
    have h1 : B.Supports (p ::ₘ (K + L)) φ := by
      simpa [Multiset.cons_add] using hφ
    have h2 : B.Supports (K + (M₁ + L)) φ := by
      have hcut := hM₁.cut_atom h1
      have heq : K + (M₁ + L) = M₁ + (K + L) := by ac_rfl
      rwa [heq]
    have h3 : B.Supports (M₂ + (M₁ + L)) φ := ih hM₂ h2
    have heq : M₁ + M₂ + L = M₂ + (M₁ + L) := by ac_rfl
    rwa [heq]

/-- Context-shifting equivalence (line 441): `Γ ⊩_B^K φ` is equivalent to
`Γ + (K.map Formula.atom) ⊩_B^∅ φ`. -/
theorem contextSupports_iff_add_atoms_empty (Γ : Multiset (Formula Atom))
    (K : Multiset Atom) (φ : Formula Atom) :
    B.ContextSupports Γ K φ ↔ B.ContextSupports (Γ + K.map Formula.atom) 0 φ := by
  constructor
  · intro h C hBC M hM
    rw [supportsMultiset_add_iff] at hM
    rcases hM with ⟨M₁, M₂, rfl, hM₁, hM₂⟩
    have h1 : C.Supports (K + M₁) φ := h C hBC M₁ hM₁
    have h2 : C.Supports (M₂ + M₁) φ := h1.cut_supportsMultiset_atoms hM₂
    rwa [zero_add, add_comm]
  · intro h C hBC M hM
    have hK : C.SupportsMultiset K (K.map Formula.atom) := C.supportsMultiset_map_atom K
    have hMK : C.SupportsMultiset (M + K) (Γ + K.map Formula.atom) := hM.add hK
    have h1 : C.Supports (0 + (M + K)) φ := h C hBC (M + K) hMK
    rw [zero_add, add_comm] at h1
    exact h1

/-- Special case of context shifting for `Γ = ∅`: `⊩_B^K φ ↔ (K.map Formula.atom) ⊩_B^∅ φ`. -/
theorem supports_iff_contextSupports_atoms_empty (K : Multiset Atom) (φ : Formula Atom) :
    B.Supports K φ ↔ B.ContextSupports (K.map Formula.atom) 0 φ := by
  rw [← B.contextSupports_zero_iff K φ, B.contextSupports_iff_add_atoms_empty 0 K φ, zero_add]

/-- Weakening of `Supports` by a structural multiset `S`: if `S` is structural in `B` and
`⊩_B^L φ`, then `⊩_B^{S, L} φ`. -/
theorem Supports.wk_of_isStructuralMultiset {B : Base At Atom} {S L : Multiset Atom}
    {φ : Formula Atom} (hS : B.IsStructuralMultiset S) (hL : B.Supports L φ) :
    B.Supports (S + L) φ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC K hKφperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hKφperp
  have hLK : C.Supports (K + L) .bot := hKφperp C C.isExtension_refl L (hL.mono hBC)
  rw [supports_bot_iff] at hLK ⊢
  have hSC : C.IsStructuralMultiset S := (hBC.isStructuralMultiset_iff S).mpr hS
  have hSLK : C.Derives (S + (K + L)) C.bot := hLK.wk_multiset_of_isStructuralMultiset hSC
  have heq : S + L + K = S + (K + L) := by ac_rfl
  rwa [heq]

/-- Contraction of `Supports` on a structural multiset `S`: if `S` is structural in `B` and
`⊩_B^{S, S, L} φ`, then `⊩_B^{S, L} φ`. -/
theorem Supports.ctr_of_isStructuralMultiset {B : Base At Atom} {S L : Multiset Atom}
    {φ : Formula Atom} (hS : B.IsStructuralMultiset S) (hSSL : B.Supports (S + S + L) φ) :
    B.Supports (S + L) φ := by
  apply B.supports_of_perp_contextSupports_bot
  rw [contextSupports_singleton_iff]
  intro C hBC K hKφperp
  rw [supports_perp_iff, contextSupports_singleton_iff] at hKφperp
  have hSSLK : C.Supports (K + (S + S + L)) .bot :=
    hKφperp C C.isExtension_refl (S + S + L) (hSSL.mono hBC)
  rw [supports_bot_iff] at hSSLK ⊢
  have hSC : C.IsStructuralMultiset S := (hBC.isStructuralMultiset_iff S).mpr hS
  have hSSLK' : C.Derives (S + S + (L + K)) C.bot := by
    have heq : S + S + (L + K) = K + (S + S + L) := by ac_rfl
    rwa [heq]
  have hSLK : C.Derives (S + (L + K)) C.bot := hSSLK'.ctr_multiset_of_isStructuralMultiset hSC
  rwa [← add_assoc] at hSLK

end Base

end Papers.arxiv_2606_13855
