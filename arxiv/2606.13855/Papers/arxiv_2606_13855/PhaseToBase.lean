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
public import Papers.arxiv_2606_13855.BaseExtension

/-!
# From Phase Semantics to Base-Extension Semantics

This module formalizes Section 3.1 and the first part of Appendix B of Ekaterina Piotrovskaya,
*From Phase Semantics to Base-extension Semantics (and back)* (`arXiv:2606.13855v2`), proved under
standard Lean axioms:

- The map `(-)_\mathbb{B} : \mathbb{P} \to \mathbb{B}` (`PhaseModel.toBase`) converting a phase
  model `P = (D_M, I, ⊥, v)` into an atomic base `P_\mathbb{B}` over carrier `P.DefinableFact`.
- Verification of the simplification remark for `n, m ≥ 0` (`PhaseModel.tensorRule_singleton_nil`,
  `PhaseModel.bang_wk_as_tensorRule_nil`,
  `PhaseModel.isStructural_toBase_iff_tensor_ineq_of_maximal`): every exponential weakening rule
  `Rule.wk L K (!a) ⊥` coincides with the `n = 1, m = 0` tensor rule `tensorRule [L] [!a] K []`
  whose side condition `[!a].prod ⊆ [].prod` holds unconditionally via `!a ⊆ 1`.
- Interpretation `⟦-⟧` of formulas (`PhaseModel.evalBaseFormula`) and atomic multisets
  (`PhaseModel.evalMultiset`) over `P_\mathbb{B}` back in `P.DefinableFact`.
- Structural atom characterization (`PhaseModel.isStructural_toBase_iff`): an atom
  `b ∈ P_\mathbb{B}` is structural if and only if `b = ⟦!α⟧` for some formula `α`.
- Atomic support-derivability equivalence (`PhaseModel.supports_toBase_atom_iff`): in
  `P_\mathbb{B}` (and any extension `C ⊇ P_\mathbb{B}`), atomic support `⊩_{P_\mathbb{B}}^L p`
  coincides with atomic derivability `L ⊢_{P_\mathbb{B}} p`.
- Soundness and completeness of atomic derivability (`PhaseModel.le_of_derives_toBase`,
  `PhaseModel.derives_toBase_of_le`, `PhaseModel.derives_toBase_iff_le`):
  `L ⊢_{P_\mathbb{B}} p ↔ ⟦L⟧ ⊆ ⟦p⟧`.
- Formula intersupport (`PhaseModel.intersupported_toBase_evalBaseFormula`): every formula
  `φ ∈ Form_{P_\mathbb{B}}` is intersupported in `P_\mathbb{B}` with its evaluated definable fact
  `⟦φ⟧` (`φ ⊣⊢_{P_\mathbb{B}} ⟦φ⟧`), proved for all connectives and exponentials.

(The two concrete benchmark examples from Section 3.1 live in `PhaseToBaseExamples.lean`.)

## Main declarations

- `Papers.arxiv_2606_13855.PhaseModel.evalBaseFormula`,
  `Papers.arxiv_2606_13855.PhaseModel.evalMultiset`
- `Papers.arxiv_2606_13855.PhaseModel.raaRule`,
  `Papers.arxiv_2606_13855.PhaseModel.tensorRule`,
  `Papers.arxiv_2606_13855.PhaseModel.interRule`,
  `Papers.arxiv_2606_13855.PhaseModel.bangPromRule`,
  `Papers.arxiv_2606_13855.PhaseModel.IsPhaseToBaseRule`,
  `Papers.arxiv_2606_13855.PhaseModel.toBase`
- `Papers.arxiv_2606_13855.PhaseModel.tensorRule_singleton_nil`,
  `Papers.arxiv_2606_13855.PhaseModel.bang_wk_as_tensorRule_nil`,
  `Papers.arxiv_2606_13855.PhaseModel.isStructural_toBase_iff_tensor_ineq_of_maximal`
- `Papers.arxiv_2606_13855.PhaseModel.isStructural_toBase_iff`
- `Papers.arxiv_2606_13855.PhaseModel.supports_toBase_atom_iff`
- `Papers.arxiv_2606_13855.PhaseModel.le_of_derives_toBase`,
  `Papers.arxiv_2606_13855.PhaseModel.derives_toBase_of_le`,
  `Papers.arxiv_2606_13855.PhaseModel.derives_toBase_iff_le`
- `Papers.arxiv_2606_13855.PhaseModel.supports_iff_supports_evalBaseFormula`,
  `Papers.arxiv_2606_13855.PhaseModel.intersupported_toBase_evalBaseFormula`

## Source correspondence

- `arxiv_main.tex`:
  - Definition 3.1 (Phase to Base, lines 461–496): `PhaseModel.toBase`,
    `PhaseModel.IsPhaseToBaseRule`
  - Remark 3.2 (lines 499–501): `PhaseModel.tensorRule_singleton_nil`,
    `PhaseModel.bang_wk_as_tensorRule_nil`,
    `PhaseModel.isStructural_toBase_iff_tensor_ineq_of_maximal`
  - Evaluation map (lines 568–569): `PhaseModel.evalBaseFormula`, `PhaseModel.evalMultiset`
  - Lemma 3.5 (lines 572–596): `PhaseModel.isStructural_toBase_iff`
  - Lemma 3.6 (lines 600–614): `PhaseModel.supports_toBase_atom_iff`
  - Lemma 3.7 (lines 616–683): `PhaseModel.le_of_derives_toBase`,
    `PhaseModel.derives_toBase_of_le`, `PhaseModel.derives_toBase_iff_le`
  - Lemma 3.8 (lines 687–703 & Appendix B lines 1222–1283):
    `PhaseModel.supports_iff_supports_evalBaseFormula`,
    `PhaseModel.intersupported_toBase_evalBaseFormula`

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_13855

universe u v

namespace PhaseModel

variable {At : Type u} {M : Type v} [CommMonoid M] (P : PhaseModel At M)

/-! ### Evaluation `⟦-⟧` of Base Formulas and Multisets in a Phase Model -/

/-- Interpretation `⟦-⟧ : Form_{P_\mathbb{B}} → D_M` of formulas over `P.DefinableFact` in the
original phase model `P`. -/
@[expose]
def evalBaseFormula (P : PhaseModel At M) : Formula P.DefinableFact → P.DefinableFact
  | .atom a => a
  | .perp φ => (evalBaseFormula P φ).perp
  | .tensor φ ψ => (evalBaseFormula P φ).tensor (evalBaseFormula P ψ)
  | .one => DefinableFact.one P
  | .parr φ ψ => (evalBaseFormula P φ).parr (evalBaseFormula P ψ)
  | .bot => DefinableFact.bot P
  | .oplus φ ψ => (evalBaseFormula P φ).oplus (evalBaseFormula P ψ)
  | .zero => DefinableFact.zero P
  | .withOp φ ψ => (evalBaseFormula P φ).withOp (evalBaseFormula P ψ)
  | .top => DefinableFact.top P
  | .bang φ => (evalBaseFormula P φ).bang
  | .quest φ => (evalBaseFormula P φ).quest

@[simp, grind =]
theorem evalBaseFormula_atom (a : P.DefinableFact) : P.evalBaseFormula (.atom a) = a := rfl

@[simp, grind =]
theorem evalBaseFormula_perp (φ : Formula P.DefinableFact) :
    P.evalBaseFormula φ.perp = (P.evalBaseFormula φ).perp := rfl

@[simp, grind =]
theorem evalBaseFormula_tensor (φ ψ : Formula P.DefinableFact) :
    P.evalBaseFormula (φ.tensor ψ) = (P.evalBaseFormula φ).tensor (P.evalBaseFormula ψ) := rfl

@[simp, grind =]
theorem evalBaseFormula_one : P.evalBaseFormula .one = DefinableFact.one P := rfl

@[simp, grind =]
theorem evalBaseFormula_parr (φ ψ : Formula P.DefinableFact) :
    P.evalBaseFormula (φ.parr ψ) = (P.evalBaseFormula φ).parr (P.evalBaseFormula ψ) := rfl

@[simp, grind =]
theorem evalBaseFormula_bot : P.evalBaseFormula .bot = DefinableFact.bot P := rfl

@[simp, grind =]
theorem evalBaseFormula_oplus (φ ψ : Formula P.DefinableFact) :
    P.evalBaseFormula (φ.oplus ψ) = (P.evalBaseFormula φ).oplus (P.evalBaseFormula ψ) := rfl

@[simp, grind =]
theorem evalBaseFormula_zero : P.evalBaseFormula .zero = DefinableFact.zero P := rfl

@[simp, grind =]
theorem evalBaseFormula_withOp (φ ψ : Formula P.DefinableFact) :
    P.evalBaseFormula (φ.withOp ψ) = (P.evalBaseFormula φ).withOp (P.evalBaseFormula ψ) := rfl

@[simp, grind =]
theorem evalBaseFormula_top : P.evalBaseFormula .top = DefinableFact.top P := rfl

@[simp, grind =]
theorem evalBaseFormula_bang (φ : Formula P.DefinableFact) :
    P.evalBaseFormula φ.bang = (P.evalBaseFormula φ).bang := rfl

@[simp, grind =]
theorem evalBaseFormula_quest (φ : Formula P.DefinableFact) :
    P.evalBaseFormula φ.quest = (P.evalBaseFormula φ).quest := rfl

@[simp, grind =]
theorem DefinableFact.one_perp : (DefinableFact.one P).perp = DefinableFact.bot P :=
  Subtype.ext PhaseSpace.Fact.one_perp

@[simp, grind =]
theorem DefinableFact.bot_perp : (DefinableFact.bot P).perp = DefinableFact.one P :=
  Subtype.ext PhaseSpace.Fact.bot_perp

@[simp, grind =]
theorem DefinableFact.one_tensor (X : P.DefinableFact) :
    (DefinableFact.one P).tensor X = X :=
  one_mul X

@[simp, grind =]
theorem DefinableFact.tensor_one (X : P.DefinableFact) :
    X.tensor (DefinableFact.one P) = X :=
  mul_one X

theorem DefinableFact.tensor_comm (X Y : P.DefinableFact) :
    X.tensor Y = Y.tensor X :=
  mul_comm X Y

/-- Interpretation `⟦L⟧ = ⨂_{l ∈ L} l` of an atomic multiset `L : Multiset P.DefinableFact`
in `P`. -/
@[expose]
def evalMultiset (L : Multiset P.DefinableFact) : P.DefinableFact :=
  L.prod

/-- Definitional unfolding of `PhaseModel.evalMultiset`. -/
theorem evalMultiset_def (L : Multiset P.DefinableFact) : P.evalMultiset L = L.prod := rfl

@[simp, grind =]
theorem evalMultiset_zero : P.evalMultiset 0 = DefinableFact.one P := rfl

@[simp, grind =]
theorem evalMultiset_singleton (a : P.DefinableFact) : P.evalMultiset {a} = a :=
  Multiset.prod_singleton a

@[simp, grind =]
theorem evalMultiset_cons (a : P.DefinableFact) (L : Multiset P.DefinableFact) :
    P.evalMultiset (a ::ₘ L) = a.tensor (P.evalMultiset L) :=
  Multiset.prod_cons a L

@[simp, grind =]
theorem evalMultiset_add (L K : Multiset P.DefinableFact) :
    P.evalMultiset (L + K) = (P.evalMultiset L).tensor (P.evalMultiset K) :=
  Multiset.prod_add L K

/-! ### Phase Model to Base `P_\mathbb{B}` -/

/-- The *reductio ad absurdum* rule in `P_\mathbb{B}`: from `L; a^\bot ⊢ ⊥`, conclude `L ⊢ a`. -/
@[expose]
def raaRule (L : Multiset P.DefinableFact) (a : P.DefinableFact) : Rule P.DefinableFact where
  premises := [⟨L, {a.perp}, DefinableFact.bot P⟩]
  conclusionCtx := L
  conclusionAtom := a

/-- The multiplicative (`⊗`) rule in `P_\mathbb{B}`: from `L_1 ⊢ a_1, ..., L_n ⊢ a_n` and
`K; b_1, ..., b_m ⊢ ⊥`, conclude `L_1 + ... + L_n + K ⊢ ⊥`. -/
@[expose]
def tensorRule (Ls : List (Multiset P.DefinableFact)) (as : List P.DefinableFact)
    (K : Multiset P.DefinableFact) (bs : List P.DefinableFact) : Rule P.DefinableFact where
  premises :=
    List.zipWith Sequent.ofCtx Ls as ++
      [⟨K, Multiset.ofList bs, DefinableFact.bot P⟩]
  conclusionCtx := Ls.sum + K
  conclusionAtom := DefinableFact.bot P

/-- The additive intersection (`∩`) rule in `P_\mathbb{B}`: from `L ⊢ a_1, ..., L ⊢ a_n` and
`K; b ⊢ ⊥`, conclude `L + K ⊢ ⊥`. -/
@[expose]
def interRule (L : Multiset P.DefinableFact) (as : List P.DefinableFact)
    (K : Multiset P.DefinableFact) (b : P.DefinableFact) : Rule P.DefinableFact where
  premises :=
    as.map (Sequent.ofCtx L) ++
      [⟨K, {b}, DefinableFact.bot P⟩]
  conclusionCtx := L + K
  conclusionAtom := DefinableFact.bot P

/-- The exponential promotion rule (`!_2`) in `P_\mathbb{B}`: from `S ⊢ a`, conclude `S ⊢ !a`. -/
@[expose]
def bangPromRule (S : Multiset P.DefinableFact) (a : P.DefinableFact) : Rule P.DefinableFact where
  premises := [Sequent.ofCtx S a]
  conclusionCtx := S
  conclusionAtom := a.bang

@[simp, grind =]
theorem premises_raaRule (L : Multiset P.DefinableFact) (a : P.DefinableFact) :
    (P.raaRule L a).premises = [⟨L, {a.perp}, DefinableFact.bot P⟩] := rfl

@[simp, grind =]
theorem conclusionCtx_raaRule (L : Multiset P.DefinableFact) (a : P.DefinableFact) :
    (P.raaRule L a).conclusionCtx = L := rfl

@[simp, grind =]
theorem conclusionAtom_raaRule (L : Multiset P.DefinableFact) (a : P.DefinableFact) :
    (P.raaRule L a).conclusionAtom = a := rfl

@[simp, grind =]
theorem premises_tensorRule (Ls : List (Multiset P.DefinableFact)) (as : List P.DefinableFact)
    (K : Multiset P.DefinableFact) (bs : List P.DefinableFact) :
    (P.tensorRule Ls as K bs).premises =
      List.zipWith Sequent.ofCtx Ls as ++ [⟨K, Multiset.ofList bs, DefinableFact.bot P⟩] := rfl

@[simp, grind =]
theorem conclusionCtx_tensorRule (Ls : List (Multiset P.DefinableFact))
    (as : List P.DefinableFact) (K : Multiset P.DefinableFact) (bs : List P.DefinableFact) :
    (P.tensorRule Ls as K bs).conclusionCtx = Ls.sum + K := rfl

@[simp, grind =]
theorem conclusionAtom_tensorRule (Ls : List (Multiset P.DefinableFact))
    (as : List P.DefinableFact) (K : Multiset P.DefinableFact) (bs : List P.DefinableFact) :
    (P.tensorRule Ls as K bs).conclusionAtom = DefinableFact.bot P := rfl

@[simp, grind =]
theorem premises_interRule (L : Multiset P.DefinableFact) (as : List P.DefinableFact)
    (K : Multiset P.DefinableFact) (b : P.DefinableFact) :
    (P.interRule L as K b).premises =
      as.map (Sequent.ofCtx L) ++ [⟨K, {b}, DefinableFact.bot P⟩] := rfl

@[simp, grind =]
theorem conclusionCtx_interRule (L : Multiset P.DefinableFact) (as : List P.DefinableFact)
    (K : Multiset P.DefinableFact) (b : P.DefinableFact) :
    (P.interRule L as K b).conclusionCtx = L + K := rfl

@[simp, grind =]
theorem conclusionAtom_interRule (L : Multiset P.DefinableFact) (as : List P.DefinableFact)
    (K : Multiset P.DefinableFact) (b : P.DefinableFact) :
    (P.interRule L as K b).conclusionAtom = DefinableFact.bot P := rfl

@[simp, grind =]
theorem premises_bangPromRule (S : Multiset P.DefinableFact) (a : P.DefinableFact) :
    (P.bangPromRule S a).premises = [Sequent.ofCtx S a] := rfl

@[simp, grind =]
theorem conclusionCtx_bangPromRule (S : Multiset P.DefinableFact) (a : P.DefinableFact) :
    (P.bangPromRule S a).conclusionCtx = S := rfl

@[simp, grind =]
theorem conclusionAtom_bangPromRule (S : Multiset P.DefinableFact) (a : P.DefinableFact) :
    (P.bangPromRule S a).conclusionAtom = a.bang := rfl

/-- Predicate characterizing the atomic rules of `P_\mathbb{B}` induced by a phase model `P`. -/
inductive IsPhaseToBaseRule (P : PhaseModel At M) : Rule P.DefinableFact → Prop
  /-- Axiom rule `p ⊢ p`. -/
  | ax (p : P.DefinableFact) : IsPhaseToBaseRule P (Rule.ax p)
  /-- Substitution rule `K ⊢ p, L; p ⊢ r ⟹ K, L ⊢ r`. -/
  | subs (K L : Multiset P.DefinableFact) (p r : P.DefinableFact) :
      IsPhaseToBaseRule P (Rule.subs K L p r)
  /-- Reductio ad absurdum `L; a^\bot ⊢ ⊥ ⟹ L ⊢ a`. -/
  | raa (L : Multiset P.DefinableFact) (a : P.DefinableFact) :
      IsPhaseToBaseRule P (P.raaRule L a)
  /-- Multiplicative rule when `⨂_{i=1}^n a_i ⊆ ⨂_{j=1}^m b_j` with `n, m ≥ 1`. -/
  | tensor (Ls : List (Multiset P.DefinableFact)) (as : List P.DefinableFact)
      (K : Multiset P.DefinableFact) (bs : List P.DefinableFact)
      (hlen : Ls.length = as.length) (has : as ≠ []) (hbs : bs ≠ [])
      (hsub : (as.prod : Set M) ⊆ (bs.prod : Set M)) :
      IsPhaseToBaseRule P (P.tensorRule Ls as K bs)
  /-- Intersection rule when `⋂_{i=1}^n a_i ⊆ b` with `n ≥ 1`. -/
  | inter (L : Multiset P.DefinableFact) (as : List P.DefinableFact)
      (K : Multiset P.DefinableFact) (b : P.DefinableFact)
      (has : as ≠ []) (hsub : (⋂ a ∈ as, (a : Set M)) ⊆ (b : Set M)) :
      IsPhaseToBaseRule P (P.interRule L as K b)
  /-- Exponential weakening rule when `b = !a`: `L ⊢ b, K ⊢ ⊥ ⟹ L, K ⊢ ⊥`. -/
  | bangWk (L K : Multiset P.DefinableFact) (a : P.DefinableFact) :
      IsPhaseToBaseRule P (Rule.wk L K a.bang (DefinableFact.bot P))
  /-- Exponential promotion rule when `b = !a` and every `s ∈ S` is of the form `!m`:
  `S ⊢ a ⟹ S ⊢ !a`. -/
  | bangProm (S : Multiset P.DefinableFact) (a : P.DefinableFact)
      (hS : ∀ s ∈ S, ∃ m : P.DefinableFact, s = m.bang) :
      IsPhaseToBaseRule P (P.bangPromRule S a)

/-- The atomic base `P_\mathbb{B}` induced by a phase model `P = (D_M, I, ⊥, v)`. -/
@[expose]
def toBase : Base At P.DefinableFact where
  rules := {r | P.IsPhaseToBaseRule r}
  bot := DefinableFact.bot P
  val := DefinableFact.ofAtom P
  ax_mem := IsPhaseToBaseRule.ax
  subs_mem := IsPhaseToBaseRule.subs

@[simp, grind =]
theorem toBase_bot : P.toBase.bot = DefinableFact.bot P := rfl

@[simp, grind =]
theorem toBase_val (a : At) : P.toBase.val a = DefinableFact.ofAtom P a := rfl

theorem mem_toBase_rules_iff {r : Rule P.DefinableFact} :
    r ∈ P.toBase.rules ↔ P.IsPhaseToBaseRule r := Iff.rfl

/-- Evaluating `(P.toBase.interpFormula A)` in `P` recovers `DefinableFact.ofFormula P A`. -/
@[simp, grind =]
theorem evalBaseFormula_interpFormula (A : Formula At) :
    P.evalBaseFormula (P.toBase.interpFormula A) = DefinableFact.ofFormula P A := by
  induction A with
  | atom a => rfl
  | perp A ih => exact Subtype.ext (congrArg PhaseSpace.Fact.perp (congrArg Subtype.val ih))
  | tensor A B ihA ihB =>
    exact Subtype.ext (congrArg₂ PhaseSpace.Fact.tensor
      (congrArg Subtype.val ihA) (congrArg Subtype.val ihB))
  | one => rfl
  | parr A B ihA ihB =>
    exact Subtype.ext (congrArg₂ PhaseSpace.Fact.parr
      (congrArg Subtype.val ihA) (congrArg Subtype.val ihB))
  | bot => rfl
  | oplus A B ihA ihB =>
    exact Subtype.ext (congrArg₂ PhaseSpace.Fact.oplus
      (congrArg Subtype.val ihA) (congrArg Subtype.val ihB))
  | zero => rfl
  | withOp A B ihA ihB =>
    exact Subtype.ext (congrArg₂ PhaseSpace.Fact.withOp
      (congrArg Subtype.val ihA) (congrArg Subtype.val ihB))
  | top => rfl
  | bang A ih => exact Subtype.ext (congrArg PhaseSpace.Fact.bang (congrArg Subtype.val ih))
  | quest A ih => exact Subtype.ext (congrArg PhaseSpace.Fact.quest (congrArg Subtype.val ih))

/-! ### Structural Atoms in `P_\mathbb{B}` and the `n, m ≥ 0` Weakening Simplification -/

/-- The `n = 1, m = 0` multiplicative rule `tensorRule [L] [b] K []` coincides with the weakening
rule `Rule.wk L K b ⊥`. -/
theorem tensorRule_singleton_nil (L K : Multiset P.DefinableFact) (b : P.DefinableFact) :
    P.tensorRule [L] [b] K [] = Rule.wk L K b (DefinableFact.bot P) := by
  refine Rule.ext rfl ?_ rfl
  simp [conclusionCtx_tensorRule]

/-- Because `!a ⊆ 1`, every exponential weakening rule `Rule.wk L K (!a) ⊥` is an instance of the
`n = 1, m = 0` multiplicative rule with side condition `[!a].prod ⊆ [].prod`. -/
theorem bang_wk_as_tensorRule_nil (L K : Multiset P.DefinableFact) (a : P.DefinableFact) :
    P.tensorRule [L] [a.bang] K [] = Rule.wk L K a.bang (DefinableFact.bot P) ∧
      (([a.bang].prod : P.DefinableFact) : Set M) ⊆ ([].prod : P.DefinableFact) := by
  refine ⟨P.tensorRule_singleton_nil L K a.bang, ?_⟩
  simp only [List.prod_singleton, List.prod_nil, DefinableFact.one_eq_one]
  exact a.1.bang_le_one

/-- A weakening rule `Rule.wk L K b ⊥` belongs to `P_\mathbb{B}` iff `b = !a` for some
`a ∈ D_M`. -/
theorem wk_mem_toBase_rules_iff (L K : Multiset P.DefinableFact) (b : P.DefinableFact) :
    Rule.wk L K b (DefinableFact.bot P) ∈ P.toBase.rules ↔
      ∃ a : P.DefinableFact, b = a.bang := by
  constructor
  · intro hr
    change P.IsPhaseToBaseRule (Rule.wk L K b (DefinableFact.bot P)) at hr
    generalize hr_eq : Rule.wk L K b (DefinableFact.bot P) = r at hr
    have heq := hr_eq.symm
    cases hr with
    | ax p =>
      have hprem := congrArg Rule.premises heq
      simp only [Rule.premises_ax, Rule.premises_wk] at hprem
      cases hprem
    | subs K' L' p r' =>
      have hprem := congrArg Rule.premises heq
      simp only [Rule.premises_subs, Rule.premises_wk, List.cons.injEq] at hprem
      have hdis := congrArg Sequent.discharged hprem.2.1
      simp only [Sequent.discharged_ofCtx] at hdis
      exact False.elim (Multiset.singleton_ne_zero p hdis)
    | raa L' a =>
      have hprem := congrArg Rule.premises heq
      simp only [raaRule, Rule.premises_wk, List.cons.injEq] at hprem
      cases hprem.2
    | tensor Ls as K' bs hlen has hbs hsub =>
      have hprem := congrArg Rule.premises heq
      have hlast :
          (P.tensorRule Ls as K' bs).premises.getLast? =
            (Rule.wk L K b (DefinableFact.bot P)).premises.getLast? :=
        congrArg List.getLast? hprem
      simp only [tensorRule, Rule.premises_wk,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      have hdis := congrArg Sequent.discharged hlast
      simp only [Sequent.discharged_ofCtx, Multiset.coe_eq_zero] at hdis
      exact False.elim (hbs hdis)
    | inter L' as K' b' has hsub =>
      have hprem := congrArg Rule.premises heq
      have hlast :
          (P.interRule L' as K' b').premises.getLast? =
            (Rule.wk L K b (DefinableFact.bot P)).premises.getLast? :=
        congrArg List.getLast? hprem
      simp only [interRule, Rule.premises_wk,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      have hdis := congrArg Sequent.discharged hlast
      simp only [Sequent.discharged_ofCtx] at hdis
      exact False.elim (Multiset.singleton_ne_zero b' hdis)
    | bangWk L' K' a =>
      have hprem := congrArg Rule.premises heq
      simp only [Rule.premises_wk, List.cons.injEq] at hprem
      have hconc := congrArg Sequent.conclusion hprem.1
      exact ⟨a, hconc.symm⟩
    | bangProm S a hS =>
      have hprem := congrArg Rule.premises heq
      simp only [bangPromRule, Rule.premises_wk, List.cons.injEq] at hprem
      cases hprem.2
  · rintro ⟨a, rfl⟩
    exact IsPhaseToBaseRule.bangWk L K a

/-- If `b = !a` in `P.DefinableFact`, then `Rule.ctr L K b ⊥` belongs to `P_\mathbb{B}`. -/
theorem ctr_mem_toBase_rules_of_bang (L K : Multiset P.DefinableFact) (a : P.DefinableFact) :
    Rule.ctr L K a.bang (DefinableFact.bot P) ∈ P.toBase.rules := by
  have hsub :
      (([a.bang].prod : P.DefinableFact) : Set M) ⊆
        ([a.bang, a.bang].prod : P.DefinableFact) := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact a.1.bang_le_bang_tensor_bang
  have hrule : P.IsPhaseToBaseRule (P.tensorRule [L] [a.bang] K [a.bang, a.bang]) :=
    .tensor [L] [a.bang] K [a.bang, a.bang] rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hsub
  have heq :
      P.tensorRule [L] [a.bang] K [a.bang, a.bang] =
        Rule.ctr L K a.bang (DefinableFact.bot P) := by
    refine Rule.ext rfl ?_ rfl
    simp [tensorRule]
  rwa [heq] at hrule

/-- Characterization of structural atoms in `P_\mathbb{B}` in terms of `DefinableFact.bang`:
`b` is structural in `P_\mathbb{B}` iff `b = !a` for some `a ∈ D_M`. -/
theorem isStructural_toBase_iff_exists_bang (b : P.DefinableFact) :
    P.toBase.IsStructural b ↔ ∃ a : P.DefinableFact, b = a.bang := by
  constructor
  · intro hb
    exact (P.wk_mem_toBase_rules_iff 0 0 b).mp (hb 0 0).1
  · rintro ⟨a, rfl⟩ L K
    exact ⟨IsPhaseToBaseRule.bangWk L K a, P.ctr_mem_toBase_rules_of_bang L K a⟩

/-- If every definable fact `b` satisfying `b ⊆ 1` and `b ⊆ b ⊗ b` is of the form `!a`, then
structurality of `b` in `P_\mathbb{B}` coincides with the `n = 1, m = 0` and `n = 1, m = 2`
multiplicative inequalities `[b].prod ⊆ [].prod` and `[b].prod ⊆ [b, b].prod`. -/
theorem isStructural_toBase_iff_tensor_ineq_of_maximal
    (hmax : ∀ b : P.DefinableFact,
      (b : Set M) ⊆ (DefinableFact.one P : Set M) →
      (b : Set M) ⊆ (b.tensor b : Set M) → ∃ a : P.DefinableFact, b = a.bang)
    (b : P.DefinableFact) :
    P.toBase.IsStructural b ↔
      (([b].prod : P.DefinableFact) : Set M) ⊆ ([].prod : P.DefinableFact) ∧
        (([b].prod : P.DefinableFact) : Set M) ⊆ ([b, b].prod : P.DefinableFact) := by
  rw [P.isStructural_toBase_iff_exists_bang]
  simp only [List.prod_cons, List.prod_nil, DefinableFact.one_eq_one,
    DefinableFact.mul_eq_tensor, DefinableFact.tensor_one]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1.bang_le_one, a.1.bang_le_bang_tensor_bang⟩
  · rintro ⟨h1, h2⟩
    exact hmax b h1 h2

/-- An atom `b ∈ P_\mathbb{B}` is structural if and only if `b = ⟦!α⟧` for some formula
`α ∈ Form_{P_\mathbb{B}}`. -/
theorem isStructural_toBase_iff (b : P.DefinableFact) :
    P.toBase.IsStructural b ↔
      ∃ α : Formula P.DefinableFact, b = P.evalBaseFormula α.bang := by
  rw [P.isStructural_toBase_iff_exists_bang]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨.atom a, rfl⟩
  · rintro ⟨α, rfl⟩
    exact ⟨P.evalBaseFormula α, rfl⟩

/-- An atomic multiset `S` is structural in `P_\mathbb{B}` iff every `s ∈ S` is of the form `!m`
for some `m ∈ D_M`. -/
theorem isStructuralMultiset_toBase_iff (S : Multiset P.DefinableFact) :
    P.toBase.IsStructuralMultiset S ↔
      ∀ s ∈ S, ∃ m : P.DefinableFact, s = m.bang :=
  forall₂_congr (fun s _ ↦ P.isStructural_toBase_iff_exists_bang s)

/-! ### Admissible Rule Helpers and Atomic Support Equivalence -/

/-- Reductio ad absurdum is admissible in any extension `C ⊇ P_\mathbb{B}`: if `L, a^\bot ⊢_C ⊥`,
then `L ⊢_C a`. -/
theorem derives_of_raa {C : Base At P.DefinableFact} (hPC : P.toBase.IsExtension C)
    {L : Multiset P.DefinableFact} {a : P.DefinableFact}
    (h : C.Derives (L + {a.perp}) (DefinableFact.bot P)) : C.Derives L a := by
  refine .rule (P.raaRule L a) (hPC.rules_subset (IsPhaseToBaseRule.raa L a)) ?_
  intro s hs
  simp only [raaRule, List.mem_singleton] at hs
  subst hs
  exact h

/-- For every `p ∈ D_M`, `p, p^\bot ⊢_{P_\mathbb{B}} ⊥`. -/
theorem derives_toBase_pair_perp_bot (p : P.DefinableFact) :
    P.toBase.Derives ({p} + {p.perp}) (DefinableFact.bot P) := by
  have hsub :
      (([p, p.perp].prod : P.DefinableFact) : Set M) ⊆
        ([DefinableFact.bot P].prod : P.DefinableFact) := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact p.1.tensor_perp_le_bot
  have hrule :
      P.IsPhaseToBaseRule (P.tensorRule [{p}, {p.perp}] [p, p.perp] 0 [DefinableFact.bot P]) :=
    .tensor [{p}, {p.perp}] [p, p.perp] 0 [DefinableFact.bot P] rfl
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hsub
  have hd :
      P.toBase.Derives ([{p}, {p.perp}].sum + 0) (DefinableFact.bot P) := by
    refine .rule (P.tensorRule [{p}, {p.perp}] [p, p.perp] 0 [DefinableFact.bot P]) hrule ?_
    intro s hs
    simp only [tensorRule, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using Base.Derives.ax p
    · simpa using Base.Derives.ax p.perp
    · simpa using Base.Derives.ax (DefinableFact.bot P)
  simpa using hd

/-- In any extension `C ⊇ P_\mathbb{B}`, atomic support `⊩_C^L p` coincides with atomic
derivability `L ⊢_C p` for every atomic `p ∈ D_M`. -/
theorem supports_atom_iff_derives_of_isExtension {C : Base At P.DefinableFact}
    (hPC : P.toBase.IsExtension C) (L : Multiset P.DefinableFact) (p : P.DefinableFact) :
    C.Supports L (.atom p) ↔ C.Derives L p := by
  constructor
  · intro h
    have hpp : C.Derives (p ::ₘ {p.perp}) C.bot := by
      rw [hPC.bot_eq, ← Multiset.singleton_add]
      exact (P.derives_toBase_pair_perp_bot p).mono hPC
    have hLp : C.Derives (L + {p.perp}) C.bot :=
      h C C.isExtension_refl {p.perp} hpp
    rw [hPC.bot_eq] at hLp
    exact P.derives_of_raa hPC hLp
  · exact Base.Derives.supports

/-- In `P_\mathbb{B}`, atomic support `⊩_{P_\mathbb{B}}^L p` coincides with atomic derivability
`L ⊢_{P_\mathbb{B}} p`. -/
theorem supports_toBase_atom_iff (L : Multiset P.DefinableFact) (p : P.DefinableFact) :
    P.toBase.Supports L (.atom p) ↔ P.toBase.Derives L p :=
  P.supports_atom_iff_derives_of_isExtension P.toBase.isExtension_refl L p

/-! ### Soundness and Completeness of `⊢_{P_\mathbb{B}}` -/

private theorem prod_zipWith_le_of_forall {Ls : List (Multiset P.DefinableFact)}
    {as : List P.DefinableFact} (hlen : Ls.length = as.length)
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

/-- Soundness of atomic derivability in `P_\mathbb{B}`: if `L ⊢_{P_\mathbb{B}} p`, then
`⟦L⟧ ⊆ ⟦p⟧`. -/
theorem le_of_derives_toBase {L : Multiset P.DefinableFact} {p : P.DefinableFact}
    (h : P.toBase.Derives L p) : (P.evalMultiset L : Set M) ⊆ (p : Set M) := by
  rw [evalMultiset_def]
  induction h with
  | ax p =>
    simp
  | rule r hr _ ih =>
    rcases hr with ⟨p⟩ | ⟨K, L, q, p⟩ | ⟨L, p⟩ |
      ⟨Ls, as, K, bs, hlen, _, _, hsub⟩ |
      ⟨L, as, K, b, has, hsub⟩ |
      ⟨L, K, a⟩ | ⟨S, a, hS⟩
    · simp
    · have hK : (K.prod : Set M) ⊆ (q : Set M) := by
        simpa using ih (Sequent.ofCtx K q) (by simp only [Rule.premises_subs, List.mem_cons,
          true_or])
      have hLq : ((L + {q}).prod : Set M) ⊆ (p : Set M) := by
        simpa using ih ⟨L, {q}, p⟩ (by simp only [Rule.premises_subs, List.mem_cons, or_true,
          true_or])
      rw [Multiset.prod_add, Multiset.prod_singleton] at hLq
      change ((K + L).prod : Set M) ⊆ (p : Set M)
      rw [Multiset.prod_add, mul_comm]
      exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono Set.Subset.rfl hK) hLq
    · have hLp : ((L + {p.perp}).prod : Set M) ⊆ (DefinableFact.bot P : Set M) := by
        simpa [raaRule] using ih ⟨L, {p.perp}, DefinableFact.bot P⟩ (by simp [raaRule])
      rw [Multiset.prod_add, Multiset.prod_singleton] at hLp
      exact (PhaseSpace.Fact.le_iff_tensor_perp_le_bot (X := L.prod.1) (Y := p.1)).mpr hLp
    · have hLs : ((Ls.sum.prod : P.DefinableFact) : Set M) ⊆ (as.prod : Set M) := by
        refine P.prod_zipWith_le_of_forall hlen (fun s hs ↦ ?_)
        exact ih s (List.mem_append_left _ hs)
      have hKbs : (((K + Multiset.ofList bs).prod : P.DefinableFact) : Set M) ⊆
          (DefinableFact.bot P : Set M) := by
        exact ih ⟨K, Multiset.ofList bs, DefinableFact.bot P⟩ (by simp [tensorRule])
      rw [Multiset.prod_add, Multiset.prod_coe] at hKbs
      change (((Ls.sum + K).prod : P.DefinableFact) : Set M) ⊆ (DefinableFact.bot P : Set M)
      rw [Multiset.prod_add, mul_comm]
      exact Set.Subset.trans
        (PhaseSpace.Fact.tensor_mono Set.Subset.rfl (Set.Subset.trans hLs hsub)) hKbs
    · have hLa : (L.prod : Set M) ⊆ ⋂ a ∈ as, (a : Set M) := by
        rw [Set.subset_iInter₂_iff]
        intro a ha
        have hmem : Sequent.ofCtx L a ∈ (P.interRule L as K b).premises :=
          List.mem_append_left _ (List.mem_map_of_mem ha)
        simpa using ih (Sequent.ofCtx L a) hmem
      have hLb : (L.prod : Set M) ⊆ (b : Set M) := Set.Subset.trans hLa hsub
      have hKb : (((K + {b}).prod : P.DefinableFact) : Set M) ⊆ (DefinableFact.bot P : Set M) :=
        ih ⟨K, {b}, DefinableFact.bot P⟩ (by simp [interRule])
      rw [Multiset.prod_add, Multiset.prod_singleton] at hKb
      change (((L + K).prod : P.DefinableFact) : Set M) ⊆ (DefinableFact.bot P : Set M)
      rw [Multiset.prod_add, mul_comm]
      exact Set.Subset.trans (PhaseSpace.Fact.tensor_mono Set.Subset.rfl hLb) hKb
    · have hL : (L.prod : Set M) ⊆ (a.bang : Set M) := by
        simpa using ih (Sequent.ofCtx L a.bang) (by simp only [Rule.premises_wk, List.mem_cons,
          true_or])
      have hK : (K.prod : Set M) ⊆ (DefinableFact.bot P : Set M) := by
        simpa using ih (Sequent.ofCtx K (DefinableFact.bot P)) (by simp only [Rule.premises_wk,
          List.mem_cons, or_true, true_or])
      change (((L + K).prod : P.DefinableFact) : Set M) ⊆ (DefinableFact.bot P : Set M)
      rw [Multiset.prod_add]
      calc
        ((L.prod * K.prod : P.DefinableFact) : Set M) ⊆
            ((a.bang * DefinableFact.bot P : P.DefinableFact) : Set M) :=
          PhaseSpace.Fact.tensor_mono hL hK
        _ ⊆ (DefinableFact.bot P : Set M) :=
          a.1.bang_tensor_le (PhaseSpace.Fact.bot P.toPhaseSpace)
    · have hSa : (S.prod : Set M) ⊆ (a : Set M) := by
        simpa [bangPromRule] using ih (Sequent.ofCtx S a) (by simp [bangPromRule])
      have hS' : ∀ s ∈ S.map Subtype.val, ∃ m : P.toPhaseSpace.Fact, s = m.bang := by
        intro s hs
        rcases Multiset.mem_map.mp hs with ⟨t, ht, rfl⟩
        rcases hS t ht with ⟨m, rfl⟩
        exact ⟨m.1, rfl⟩
      have hSa' : (((S.map Subtype.val).prod : P.toPhaseSpace.Fact) : Set M) ⊆ a.1 := by
        rwa [← DefinableFact.val_prod]
      have hbang := PhaseSpace.Fact.multiset_prod_le_bang hS' hSa'
      rwa [← DefinableFact.val_prod] at hbang

/-- Completeness of atomic derivability in `P_\mathbb{B}`: if `⟦L⟧ ⊆ p`, then
`L ⊢_{P_\mathbb{B}} p`. -/
theorem derives_toBase_of_le {L : Multiset P.DefinableFact} {p : P.DefinableFact}
    (h : (P.evalMultiset L : Set M) ⊆ (p : Set M)) : P.toBase.Derives L p := by
  have hsum_aux : ∀ l : List P.DefinableFact,
      (l.map (fun a ↦ ({a} : Multiset P.DefinableFact))).sum = Multiset.ofList l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, Multiset.singleton_add]
      rfl
  rw [evalMultiset_def] at h
  have hbot : ((L.prod * p.perp : P.DefinableFact) : Set M) ⊆ (DefinableFact.bot P : Set M) :=
    (PhaseSpace.Fact.le_iff_tensor_perp_le_bot (X := L.prod.1) (Y := p.1)).mp h
  apply P.derives_of_raa P.toBase.isExtension_refl
  rcases Quotient.exists_rep L with ⟨as, rfl⟩
  let as' : List P.DefinableFact := as ++ [p.perp]
  let Ls' : List (Multiset P.DefinableFact) := as'.map (fun a ↦ ({a} : Multiset P.DefinableFact))
  have has' : as' ≠ [] := by simp [as']
  have hlen : Ls'.length = as'.length := List.length_map _
  have hprod : as'.prod = (Multiset.ofList as).prod * p.perp := by
    simp [as', List.prod_append]
  have hsub : (as'.prod : Set M) ⊆ ([DefinableFact.bot P].prod : P.DefinableFact) := by
    simpa [hprod] using hbot
  have hsum : Ls'.sum = Multiset.ofList as + {p.perp} := by
    simp only [Ls', as', List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero, hsum_aux]
  have hrule : P.IsPhaseToBaseRule (P.tensorRule Ls' as' 0 [DefinableFact.bot P]) :=
    .tensor Ls' as' 0 [DefinableFact.bot P] hlen has' (List.cons_ne_nil _ _) hsub
  have hd : P.toBase.Derives (Ls'.sum + 0) (DefinableFact.bot P) := by
    refine .rule (P.tensorRule Ls' as' 0 [DefinableFact.bot P]) hrule ?_
    intro s hs
    simp only [tensorRule, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · have hzip :
          List.zipWith Sequent.ofCtx Ls' as' =
            as'.map (fun a ↦ Sequent.ofCtx {a} a) := by
        simp only [Ls']
        induction as' with
        | nil => rfl
        | cons a tl ih => simp [ih]
      rw [hzip, List.mem_map] at hs
      rcases hs with ⟨a, _, rfl⟩
      simpa using Base.Derives.ax a
    · simpa using Base.Derives.ax (DefinableFact.bot P)
  rwa [add_zero, hsum] at hd

/-- Exact equivalence between atomic derivability in `P_\mathbb{B}` and inclusion in `P`:
`L ⊢_{P_\mathbb{B}} p ↔ ⟦L⟧ ⊆ ⟦p⟧`. -/
theorem derives_toBase_iff_le (L : Multiset P.DefinableFact) (p : P.DefinableFact) :
    P.toBase.Derives L p ↔ (P.evalMultiset L : Set M) ⊆ (p : Set M) :=
  ⟨P.le_of_derives_toBase, P.derives_toBase_of_le⟩

/-- In any extension `C ⊇ P_\mathbb{B}`, `⟦L⟧ ⊆ p` implies `L ⊢_C p`. -/
theorem derives_of_le_of_isExtension {C : Base At P.DefinableFact}
    (hPC : P.toBase.IsExtension C) {L : Multiset P.DefinableFact} {p : P.DefinableFact}
    (h : (P.evalMultiset L : Set M) ⊆ (p : Set M)) : C.Derives L p :=
  (P.derives_toBase_of_le h).mono hPC

/-! ### Intersupport Between Formulas and Evaluated Definable Facts -/

/-- For every formula `φ ∈ Form_{P_\mathbb{B}}`, every extension `C ⊇ P_\mathbb{B}`, and every
atomic multiset `L`, `⊩_C^L φ ↔ ⊩_C^L ⟦φ⟧`. -/
theorem supports_iff_supports_evalBaseFormula (φ : Formula P.DefinableFact)
    {C : Base At P.DefinableFact} (hPC : P.toBase.IsExtension C)
    (L : Multiset P.DefinableFact) :
    C.Supports L φ ↔ C.Supports L (.atom (P.evalBaseFormula φ)) := by
  induction φ generalizing C L with
  | atom p =>
    rfl
  | bot =>
    rw [evalBaseFormula_bot, C.supports_bot_iff,
      P.supports_atom_iff_derives_of_isExtension hPC, hPC.bot_eq, toBase_bot]
  | perp α ih =>
    rw [evalBaseFormula_perp, C.supports_perp_iff, C.contextSupports_singleton_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    constructor
    · intro h
      have hα : C.Supports {P.evalBaseFormula α} α :=
        (ih hPC {P.evalBaseFormula α}).mpr
          ((P.supports_atom_iff_derives_of_isExtension hPC _ _).mpr (.ax _))
      have hbot : C.Supports (L + {P.evalBaseFormula α}) .bot :=
        h C C.isExtension_refl {P.evalBaseFormula α} hα
      rw [C.supports_bot_iff, hPC.bot_eq, toBase_bot] at hbot
      have hbot' : C.Derives (L + {(P.evalBaseFormula α).perp.perp}) (DefinableFact.bot P) := by
        simpa using hbot
      exact P.derives_of_raa hPC hbot'
    · intro hL D hCD K hKα
      have hPC' := hPC.trans hCD
      have hK : D.Derives K (P.evalBaseFormula α) :=
        (P.supports_atom_iff_derives_of_isExtension hPC' K _).mp ((ih hPC' K).mp hKα)
      have hL' : D.Derives L (P.evalBaseFormula α).perp := hL.mono hCD
      have hpair : D.Derives ({P.evalBaseFormula α} + {(P.evalBaseFormula α).perp}) D.bot := by
        rw [hPC'.bot_eq, toBase_bot]
        exact (P.derives_toBase_pair_perp_bot (P.evalBaseFormula α)).mono hPC'
      have h1 : D.Derives (L + {P.evalBaseFormula α}) D.bot := hL'.subs hpair
      have h2 : D.Derives (K + L) D.bot := hK.subs h1
      rw [D.supports_bot_iff, add_comm]
      exact h2
  | tensor α β ihα ihβ =>
    rw [evalBaseFormula_tensor, C.supports_tensor_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    constructor
    · intro h
      let a := P.evalBaseFormula α
      let b := P.evalBaseFormula β
      have hαβ : C.ContextSupports (α ::ₘ {β}) {(a.tensor b).perp} .bot := by
        rw [C.contextSupports_pair_iff]
        intro D hCD K₁ K₂ hK₁ hK₂
        have hPC' := hPC.trans hCD
        have hd₁ : D.Derives K₁ a :=
          (P.supports_atom_iff_derives_of_isExtension hPC' K₁ a).mp ((ihα hPC' K₁).mp hK₁)
        have hd₂ : D.Derives K₂ b :=
          (P.supports_atom_iff_derives_of_isExtension hPC' K₂ b).mp ((ihβ hPC' K₂).mp hK₂)
        have hsub : (P.evalMultiset ({a} + {b} + {(a.tensor b).perp}) : Set M) ⊆
            (DefinableFact.bot P : Set M) := by
          simp only [evalMultiset_add, evalMultiset_singleton]
          exact (a.tensor b).1.tensor_perp_le_bot
        have h3 : D.Derives ({a} + {b} + {(a.tensor b).perp}) D.bot := by
          rw [hPC'.bot_eq, toBase_bot]
          exact P.derives_of_le_of_isExtension hPC' hsub
        have h4 : D.Derives (K₂ + ({a} + {(a.tensor b).perp})) D.bot := by
          have h3' : D.Derives (({a} + {(a.tensor b).perp}) + {b}) D.bot := by
            have heq :
                ({a} : Multiset P.DefinableFact) + {(a.tensor b).perp} + {b} =
                  {a} + {b} + {(a.tensor b).perp} := by
              ac_rfl
            rwa [heq]
          exact hd₂.subs h3'
        have h5 : D.Derives (K₁ + (K₂ + {(a.tensor b).perp})) D.bot := by
          have h4' : D.Derives ((K₂ + {(a.tensor b).perp}) + {a}) D.bot := by
            have heq : K₂ + {(a.tensor b).perp} + {a} = K₂ + ({a} + {(a.tensor b).perp}) := by
              ac_rfl
            rwa [heq]
          exact hd₁.subs h4'
        rw [D.supports_bot_iff]
        have heq : {(a.tensor b).perp} + K₁ + K₂ = K₁ + (K₂ + {(a.tensor b).perp}) := by ac_rfl
        rwa [heq]
      have hbot : C.Supports (L + {(a.tensor b).perp}) .bot :=
        h C C.isExtension_refl {(a.tensor b).perp} hαβ
      rw [C.supports_bot_iff, hPC.bot_eq, toBase_bot] at hbot
      exact P.derives_of_raa hPC hbot
    · intro hL D hCD K hαβK
      have hPC' := hPC.trans hCD
      let a := P.evalBaseFormula α
      let b := P.evalBaseFormula β
      rw [D.contextSupports_pair_iff] at hαβK
      have ha : D.Supports {a} α :=
        (ihα hPC' {a}).mpr ((P.supports_atom_iff_derives_of_isExtension hPC' {a} a).mpr (.ax a))
      have hb : D.Supports {b} β :=
        (ihβ hPC' {b}).mpr ((P.supports_atom_iff_derives_of_isExtension hPC' {b} b).mpr (.ax b))
      have hKab : D.Derives (K + {a} + {b}) D.bot :=
        (D.supports_bot_iff _).mp (hαβK D D.isExtension_refl {a} {b} ha hb)
      have hsub :
          (([a.tensor b].prod : P.DefinableFact) : Set M) ⊆ ([a, b].prod : P.DefinableFact) := by
        simp
      have hrule : P.IsPhaseToBaseRule (P.tensorRule [L] [a.tensor b] K [a, b]) :=
        .tensor [L] [a.tensor b] K [a, b] rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hsub
      rw [D.supports_bot_iff, hPC'.bot_eq, toBase_bot]
      have hd : D.Derives ([L].sum + K) (DefinableFact.bot P) := by
        refine .rule (P.tensorRule [L] [a.tensor b] K [a, b]) (hPC'.rules_subset hrule) ?_
        intro s hs
        simp only [tensorRule, List.zipWith, List.singleton_append, List.mem_cons,
          List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · simpa using hL.mono hCD
        · have hKab' : D.Derives (K + (a ::ₘ {b})) (DefinableFact.bot P) := by
            rw [← toBase_bot, ← hPC'.bot_eq]
            have heq : K + (a ::ₘ {b}) = K + {a} + {b} := by
              simp only [← Multiset.singleton_add]
              ac_rfl
            rwa [heq]
          exact hKab'
      simpa using hd
  | one =>
    rw [evalBaseFormula_one, C.supports_one_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    constructor
    · intro h
      have hbot : C.Supports {(DefinableFact.one P).perp} .bot := by
        rw [C.supports_bot_iff, hPC.bot_eq, toBase_bot]
        have hsub : (P.evalMultiset {(DefinableFact.one P).perp} : Set M) ⊆
            (DefinableFact.bot P : Set M) := by
          simp
        exact P.derives_of_le_of_isExtension hPC hsub
      have hL1 := h C C.isExtension_refl {(DefinableFact.one P).perp} hbot
      rw [C.supports_bot_iff, hPC.bot_eq, toBase_bot] at hL1
      exact P.derives_of_raa hPC hL1
    · intro hL D hCD K hK
      have hPC' := hPC.trans hCD
      rw [D.supports_bot_iff] at hK ⊢
      have hL' : D.Derives L (DefinableFact.one P) := hL.mono hCD
      have h1bot : D.Derives ({DefinableFact.one P} + {D.bot}) D.bot := by
        rw [hPC'.bot_eq, toBase_bot]
        have hsub : (P.evalMultiset ({DefinableFact.one P} + {DefinableFact.bot P}) : Set M) ⊆
            (DefinableFact.bot P : Set M) := by
          simp
        exact P.derives_of_le_of_isExtension hPC' hsub
      have hLbot : D.Derives (L + {D.bot}) D.bot := by
        have h1bot' : D.Derives ({D.bot} + {DefinableFact.one P}) D.bot := by
          rwa [add_comm]
        exact hL'.subs h1bot'
      have hKL : D.Derives (K + L) D.bot := hK.subs hLbot
      rwa [add_comm]
  | parr α β ihα ihβ =>
    rw [evalBaseFormula_parr, C.supports_parr_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    constructor
    · intro h
      let a := P.evalBaseFormula α
      let b := P.evalBaseFormula β
      have hα : C.ContextSupports {α} {a.perp} .bot := by
        rw [C.contextSupports_singleton_iff]
        intro D hCD K hKα
        have hPC' := hPC.trans hCD
        have hd : D.Derives K a :=
          (P.supports_atom_iff_derives_of_isExtension hPC' K a).mp ((ihα hPC' K).mp hKα)
        have hpair : D.Derives ({a.perp} + {a}) D.bot := by
          rw [hPC'.bot_eq, toBase_bot, add_comm]
          exact (P.derives_toBase_pair_perp_bot a).mono hPC'
        rw [D.supports_bot_iff, add_comm]
        exact hd.subs hpair
      have hβ : C.ContextSupports {β} {b.perp} .bot := by
        rw [C.contextSupports_singleton_iff]
        intro D hCD K hKβ
        have hPC' := hPC.trans hCD
        have hd : D.Derives K b :=
          (P.supports_atom_iff_derives_of_isExtension hPC' K b).mp ((ihβ hPC' K).mp hKβ)
        have hpair : D.Derives ({b.perp} + {b}) D.bot := by
          rw [hPC'.bot_eq, toBase_bot, add_comm]
          exact (P.derives_toBase_pair_perp_bot b).mono hPC'
        rw [D.supports_bot_iff, add_comm]
        exact hd.subs hpair
      have hLab : C.Derives (L + {a.perp} + {b.perp}) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC.bot_eq, ← C.supports_bot_iff]
        exact h C C.isExtension_refl {a.perp} {b.perp} hα hβ
      have hsub :
          (([((a.parr b).perp)].prod : P.DefinableFact) : Set M) ⊆
            ([a.perp, b.perp].prod : P.DefinableFact) := by
        simp only [List.prod_cons, List.prod_nil, mul_one, DefinableFact.mul_eq_tensor,
          ← DefinableFact.coe_val, DefinableFact.val_perp, DefinableFact.val_parr,
          DefinableFact.val_tensor, PhaseSpace.Fact.parr_perp, Set.Subset.rfl]
      have hrule :
          P.IsPhaseToBaseRule
            (P.tensorRule [{(a.parr b).perp}] [(a.parr b).perp] L [a.perp, b.perp]) :=
        .tensor [{(a.parr b).perp}] [(a.parr b).perp] L [a.perp, b.perp] rfl
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hsub
      have hLparr : C.Derives (L + {(a.parr b).perp}) (DefinableFact.bot P) := by
        have hd : C.Derives ([{(a.parr b).perp}].sum + L) (DefinableFact.bot P) := by
          refine .rule (P.tensorRule [{(a.parr b).perp}] [(a.parr b).perp] L [a.perp, b.perp])
            (hPC.rules_subset hrule) ?_
          intro s hs
          simp only [tensorRule, List.zipWith, List.singleton_append, List.mem_cons,
            List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · simpa using Base.Derives.ax (a.parr b).perp
          · change C.Derives (L + (a.perp ::ₘ {b.perp})) (DefinableFact.bot P)
            have heq : L + (a.perp ::ₘ {b.perp}) = L + {a.perp} + {b.perp} := by
              simp only [← Multiset.singleton_add]
              ac_rfl
            rwa [heq]
        simpa [add_comm] using hd
      exact P.derives_of_raa hPC hLparr
    · intro hL D hCD K N hαK hβN
      have hPC' := hPC.trans hCD
      let a := P.evalBaseFormula α
      let b := P.evalBaseFormula β
      rw [D.contextSupports_singleton_iff] at hαK hβN
      have ha : D.Supports {a} α :=
        (ihα hPC' {a}).mpr ((P.supports_atom_iff_derives_of_isExtension hPC' {a} a).mpr (.ax a))
      have hb : D.Supports {b} β :=
        (ihβ hPC' {b}).mpr ((P.supports_atom_iff_derives_of_isExtension hPC' {b} b).mpr (.ax b))
      have hKa : D.Derives (K + {a}) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC'.bot_eq, ← D.supports_bot_iff]
        exact hαK D D.isExtension_refl {a} ha
      have hNb : D.Derives (N + {b}) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC'.bot_eq, ← D.supports_bot_iff]
        exact hβN D D.isExtension_refl {b} hb
      have hKa' : D.Derives K a.perp := by
        have h1 : D.Derives (K + {a.perp.perp}) (DefinableFact.bot P) := by
          simpa using hKa
        exact P.derives_of_raa hPC' h1
      have hNb' : D.Derives N b.perp := by
        have h1 : D.Derives (N + {b.perp.perp}) (DefinableFact.bot P) := by
          simpa using hNb
        exact P.derives_of_raa hPC' h1
      have hsub : (P.evalMultiset ({a.parr b} + {a.perp} + {b.perp}) : Set M) ⊆
          (DefinableFact.bot P : Set M) := by
        simp only [evalMultiset_add, evalMultiset_singleton]
        have heq : (a.parr b).1.perp = a.1.perp.tensor b.1.perp := a.1.parr_perp b.1
        change (((a.parr b).1.tensor a.1.perp).tensor b.1.perp : Set M) ⊆
          PhaseSpace.Fact.bot P.toPhaseSpace
        rw [PhaseSpace.Fact.tensor_assoc, ← heq]
        exact (a.parr b).1.tensor_perp_le_bot
      have h3 : D.Derives ({a.parr b} + {a.perp} + {b.perp}) D.bot := by
        rw [hPC'.bot_eq, toBase_bot]
        exact P.derives_of_le_of_isExtension hPC' hsub
      have h4 : D.Derives (N + ({a.parr b} + {a.perp})) D.bot := hNb'.subs h3
      have h5 : D.Derives (K + (N + {a.parr b})) D.bot := by
        have h4' : D.Derives ((N + {a.parr b}) + {a.perp}) D.bot := by
          have heq : N + {a.parr b} + {a.perp} = N + ({a.parr b} + {a.perp}) := by ac_rfl
          rwa [heq]
        exact hKa'.subs h4'
      rw [← add_assoc] at h5
      have h6 : D.Derives (L + (K + N)) D.bot := (hL.mono hCD).subs h5
      rw [D.supports_bot_iff]
      rwa [← add_assoc] at h6
  | withOp α β ihα ihβ =>
    rw [evalBaseFormula_withOp, C.supports_withOp_iff, ihα hPC L, ihβ hPC L,
      P.supports_atom_iff_derives_of_isExtension hPC,
      P.supports_atom_iff_derives_of_isExtension hPC,
      P.supports_atom_iff_derives_of_isExtension hPC]
    let a := P.evalBaseFormula α
    let b := P.evalBaseFormula β
    constructor
    · rintro ⟨ha, hb⟩
      have hsub :
          (⋂ x ∈ ([a, b] : List P.DefinableFact), (x : Set M)) ⊆ (a.withOp b : Set M) := by
        intro m hm
        simp only [Set.mem_iInter, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hm
        exact hm
      have hrule :
          P.IsPhaseToBaseRule (P.interRule L [a, b] {(a.withOp b).perp} (a.withOp b)) :=
        .inter L [a, b] {(a.withOp b).perp} (a.withOp b) (List.cons_ne_nil _ _) hsub
      have hbot : C.Derives (L + {(a.withOp b).perp}) (DefinableFact.bot P) := by
        refine .rule (P.interRule L [a, b] {(a.withOp b).perp} (a.withOp b))
          (hPC.rules_subset hrule) ?_
        intro s hs
        simp only [interRule, List.map, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · simpa using ha
        · simpa using hb
        · have hpair := (P.derives_toBase_pair_perp_bot (a.withOp b)).mono hPC
          simpa [add_comm] using hpair
      exact P.derives_of_raa hPC hbot
    · intro hL
      have ha : C.Derives L a := by
        have hsub : (P.evalMultiset {a.withOp b} : Set M) ⊆ (a : Set M) := by
          rw [evalMultiset_singleton, ← DefinableFact.coe_val, DefinableFact.val_withOp,
            PhaseSpace.Fact.coe_withOp]
          exact Set.inter_subset_left
        have hd : C.Derives (0 + {a.withOp b}) a := by
          simpa using P.derives_of_le_of_isExtension hPC hsub
        simpa using hL.subs hd
      have hb : C.Derives L b := by
        have hsub : (P.evalMultiset {a.withOp b} : Set M) ⊆ (b : Set M) := by
          rw [evalMultiset_singleton, ← DefinableFact.coe_val, DefinableFact.val_withOp,
            PhaseSpace.Fact.coe_withOp]
          exact Set.inter_subset_right
        have hd : C.Derives (0 + {a.withOp b}) b := by
          simpa using P.derives_of_le_of_isExtension hPC hsub
        simpa using hL.subs hd
      exact ⟨ha, hb⟩
  | oplus α β ihα ihβ =>
    rw [evalBaseFormula_oplus, C.supports_oplus_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    let a := P.evalBaseFormula α
    let b := P.evalBaseFormula β
    constructor
    · intro h
      have hα : C.ContextSupports {α} {(a.oplus b).perp} .bot := by
        rw [C.contextSupports_singleton_iff]
        intro D hCD K hKα
        have hPC' := hPC.trans hCD
        have hd : D.Derives K a :=
          (P.supports_atom_iff_derives_of_isExtension hPC' K a).mp ((ihα hPC' K).mp hKα)
        have hsub : (P.evalMultiset ({(a.oplus b).perp} + {a}) : Set M) ⊆
            (DefinableFact.bot P : Set M) := by
          simp only [evalMultiset_add, evalMultiset_singleton, ← DefinableFact.coe_val,
            DefinableFact.val_tensor, DefinableFact.val_perp, DefinableFact.val_bot]
          rw [PhaseSpace.Fact.tensor_comm]
          refine Set.Subset.trans
            (PhaseSpace.Fact.tensor_mono
              (P.toPhaseSpace.subset_biorth _ |>.trans' Set.subset_union_left) Set.Subset.rfl)
            (a.oplus b).1.tensor_perp_le_bot
        rw [D.supports_bot_iff, hPC'.bot_eq, toBase_bot, add_comm]
        have hd2 : D.Derives ({(a.oplus b).perp} + {a}) (DefinableFact.bot P) :=
          P.derives_of_le_of_isExtension hPC' hsub
        exact hd.subs hd2
      have hβ : C.ContextSupports {β} {(a.oplus b).perp} .bot := by
        rw [C.contextSupports_singleton_iff]
        intro D hCD K hKβ
        have hPC' := hPC.trans hCD
        have hd : D.Derives K b :=
          (P.supports_atom_iff_derives_of_isExtension hPC' K b).mp ((ihβ hPC' K).mp hKβ)
        have hsub : (P.evalMultiset ({(a.oplus b).perp} + {b}) : Set M) ⊆
            (DefinableFact.bot P : Set M) := by
          simp only [evalMultiset_add, evalMultiset_singleton, ← DefinableFact.coe_val,
            DefinableFact.val_tensor, DefinableFact.val_perp, DefinableFact.val_bot]
          rw [PhaseSpace.Fact.tensor_comm]
          refine Set.Subset.trans
            (PhaseSpace.Fact.tensor_mono
              (P.toPhaseSpace.subset_biorth _ |>.trans' Set.subset_union_right) Set.Subset.rfl)
            (a.oplus b).1.tensor_perp_le_bot
        rw [D.supports_bot_iff, hPC'.bot_eq, toBase_bot, add_comm]
        have hd2 : D.Derives ({(a.oplus b).perp} + {b}) (DefinableFact.bot P) :=
          P.derives_of_le_of_isExtension hPC' hsub
        exact hd.subs hd2
      have hbot : C.Derives (L + {(a.oplus b).perp}) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC.bot_eq, ← C.supports_bot_iff]
        exact h C C.isExtension_refl {(a.oplus b).perp} hα hβ
      exact P.derives_of_raa hPC hbot
    · intro hL D hCD K hαK hβK
      have hPC' := hPC.trans hCD
      rw [D.contextSupports_singleton_iff] at hαK hβK
      have ha : D.Supports {a} α :=
        (ihα hPC' {a}).mpr ((P.supports_atom_iff_derives_of_isExtension hPC' {a} a).mpr (.ax a))
      have hb : D.Supports {b} β :=
        (ihβ hPC' {b}).mpr ((P.supports_atom_iff_derives_of_isExtension hPC' {b} b).mpr (.ax b))
      have hKa : D.Derives K a.perp := by
        have h0 : D.Supports (K + {a}) .bot := hαK D D.isExtension_refl {a} ha
        rw [D.supports_bot_iff, hPC'.bot_eq, toBase_bot] at h0
        have h1 : D.Derives (K + {a.perp.perp}) (DefinableFact.bot P) := by
          simpa using h0
        exact P.derives_of_raa hPC' h1
      have hKb : D.Derives K b.perp := by
        have h0 : D.Supports (K + {b}) .bot := hβK D D.isExtension_refl {b} hb
        rw [D.supports_bot_iff, hPC'.bot_eq, toBase_bot] at h0
        have h1 : D.Derives (K + {b.perp.perp}) (DefinableFact.bot P) := by
          simpa using h0
        exact P.derives_of_raa hPC' h1
      have hsub :
          (⋂ x ∈ ([a.perp, b.perp] : List P.DefinableFact), (x : Set M)) ⊆
            ((a.oplus b).perp : Set M) := by
        intro m hm
        simp only [Set.mem_iInter, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hm
        have heq : (a.oplus b).1.perp = a.1.perp.withOp b.1.perp := a.1.oplus_perp b.1
        change m ∈ ((a.oplus b).1.perp : Set M)
        rw [heq]
        exact hm
      have hrule :
          P.IsPhaseToBaseRule (P.interRule K [a.perp, b.perp] L (a.oplus b).perp) :=
        .inter K [a.perp, b.perp] L (a.oplus b).perp (List.cons_ne_nil _ _) hsub
      have hKL : D.Derives (K + L) (DefinableFact.bot P) := by
        refine .rule (P.interRule K [a.perp, b.perp] L (a.oplus b).perp)
          (hPC'.rules_subset hrule) ?_
        intro s hs
        simp only [interRule, List.map, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · simpa using hKa
        · simpa using hKb
        · have hpair : D.Derives ({a.oplus b} + {(a.oplus b).perp}) (DefinableFact.bot P) :=
            (P.derives_toBase_pair_perp_bot (a.oplus b)).mono hPC'
          have hpair' : D.Derives ({(a.oplus b).perp} + {a.oplus b}) (DefinableFact.bot P) := by
            rwa [add_comm]
          exact (hL.mono hCD).subs hpair'
      rw [D.supports_bot_iff, hPC'.bot_eq, toBase_bot, add_comm]
      exact hKL
  | top =>
    rw [evalBaseFormula_top, P.supports_atom_iff_derives_of_isExtension hPC]
    simp only [Base.supports_top, true_iff]
    exact P.derives_of_le_of_isExtension hPC (Set.subset_univ _)
  | zero =>
    rw [evalBaseFormula_zero, C.supports_zero_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    constructor
    · intro h
      have hbot : C.Derives (L + {(DefinableFact.zero P).perp}) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC.bot_eq, ← C.supports_bot_iff]
        exact h {(DefinableFact.zero P).perp}
      exact P.derives_of_raa hPC hbot
    · intro hL K
      rw [C.supports_bot_iff, hPC.bot_eq, toBase_bot]
      have hsub : (P.evalMultiset (K + {DefinableFact.zero P}) : Set M) ⊆
          (DefinableFact.bot P : Set M) := by
        simp only [evalMultiset_add, evalMultiset_singleton]
        change ((K.prod.1.tensor (PhaseSpace.Fact.zero P.toPhaseSpace)) : Set M) ⊆
          PhaseSpace.Fact.bot P.toPhaseSpace
        rw [PhaseSpace.Fact.tensor_zero]
        have h0top :
            ((PhaseSpace.Fact.zero P.toPhaseSpace).tensor
              (PhaseSpace.Fact.top P.toPhaseSpace) : Set M) ⊆
              PhaseSpace.Fact.bot P.toPhaseSpace := by
          rw [← PhaseSpace.Fact.zero_perp]
          exact (PhaseSpace.Fact.zero P.toPhaseSpace).tensor_perp_le_bot
        simpa [PhaseSpace.Fact.zero_tensor] using h0top
      have hK0 : C.Derives (K + {DefinableFact.zero P}) (DefinableFact.bot P) :=
        P.derives_of_le_of_isExtension hPC hsub
      exact hL.subs hK0
  | bang α ih =>
    rw [evalBaseFormula_bang, C.supports_bang_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    let a := P.evalBaseFormula α
    constructor
    · intro h
      have hLbang : C.Derives (L + {a.bang.perp}) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC.bot_eq, ← C.supports_bot_iff]
        refine h C C.isExtension_refl {a.bang.perp} (fun D hCD S hSC hSα ↦ ?_)
        have hPC' := hPC.trans hCD
        have hSP : P.toBase.IsStructuralMultiset S :=
          (hPC.isStructuralMultiset_iff S).mp hSC
        have hSm : ∀ s ∈ S, ∃ m : P.DefinableFact, s = m.bang :=
          (P.isStructuralMultiset_toBase_iff S).mp hSP
        have hSa : D.Derives S a :=
          (P.supports_atom_iff_derives_of_isExtension hPC' S a).mp ((ih hPC' S).mp hSα)
        have hSbang : D.Derives S a.bang := by
          refine .rule (P.bangPromRule S a)
            (hPC'.rules_subset (IsPhaseToBaseRule.bangProm S a hSm)) ?_
          intro s hs
          simp only [bangPromRule, List.mem_singleton] at hs
          subst hs
          simpa using hSa
        have hpair : D.Derives ({a.bang.perp} + {a.bang}) D.bot := by
          rw [hPC'.bot_eq, toBase_bot, add_comm]
          exact (P.derives_toBase_pair_perp_bot a.bang).mono hPC'
        rw [D.supports_bot_iff]
        exact hSbang.subs hpair
      exact P.derives_of_raa hPC hLbang
    · intro hL D hCD K hE
      have hPC' := hPC.trans hCD
      have hSstruct : C.IsStructuralMultiset {a.bang} := by
        rw [hPC.isStructuralMultiset_iff, P.isStructuralMultiset_toBase_iff]
        intro s hs
        rw [Multiset.mem_singleton] at hs
        exact ⟨a, hs⟩
      have hbang_a : D.Derives {a.bang} a := by
        have hsub : (P.evalMultiset {a.bang} : Set M) ⊆ (a : Set M) := by
          rw [evalMultiset_singleton]
          exact a.1.bang_le
        exact P.derives_of_le_of_isExtension hPC' hsub
      have hSα : D.Supports {a.bang} α :=
        (ih hPC' {a.bang}).mpr
          ((P.supports_atom_iff_derives_of_isExtension hPC' {a.bang} a).mpr hbang_a)
      have hbangK : D.Derives (K + {a.bang}) D.bot := by
        rw [add_comm, ← D.supports_bot_iff]
        exact hE D D.isExtension_refl {a.bang} hSstruct hSα
      rw [D.supports_bot_iff]
      exact (hL.mono hCD).subs hbangK
  | quest α ih =>
    rw [evalBaseFormula_quest, C.supports_quest_iff,
      P.supports_atom_iff_derives_of_isExtension hPC]
    let a := P.evalBaseFormula α
    constructor
    · intro h
      have hSstruct : C.IsStructuralMultiset {a.perp.bang} := by
        rw [hPC.isStructuralMultiset_iff, P.isStructuralMultiset_toBase_iff]
        intro s hs
        rw [Multiset.mem_singleton] at hs
        exact ⟨a.perp, hs⟩
      have hαS : C.ContextSupports {α} {a.perp.bang} .bot := by
        rw [C.contextSupports_singleton_iff]
        intro D hCD K hKα
        have hPC' := hPC.trans hCD
        have hKa : D.Derives K a :=
          (P.supports_atom_iff_derives_of_isExtension hPC' K a).mp ((ih hPC' K).mp hKα)
        have hsub : (P.evalMultiset ({a.perp.bang} + {a}) : Set M) ⊆
            (DefinableFact.bot P : Set M) := by
          simp only [evalMultiset_add, evalMultiset_singleton]
          exact Set.Subset.trans
            (PhaseSpace.Fact.tensor_mono a.1.perp.bang_le Set.Subset.rfl)
            a.1.perp_tensor_le_bot
        have h1 : D.Derives ({a.perp.bang} + {a}) D.bot := by
          rw [hPC'.bot_eq, toBase_bot]
          exact P.derives_of_le_of_isExtension hPC' hsub
        rw [D.supports_bot_iff, add_comm]
        exact hKa.subs h1
      have hSL : C.Derives ({a.perp.bang} + L) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC.bot_eq, ← C.supports_bot_iff]
        exact h C C.isExtension_refl {a.perp.bang} hSstruct hαS
      have hqperp : a.quest.perp = a.perp.bang := Subtype.ext (a.1.quest_perp)
      have hLq : C.Derives (L + {a.quest.perp}) (DefinableFact.bot P) := by
        rwa [hqperp, add_comm]
      exact P.derives_of_raa hPC hLq
    · intro hL D hCD S hSC hαS
      have hPC' := hPC.trans hCD
      have hSP : P.toBase.IsStructuralMultiset S :=
        (hPC.isStructuralMultiset_iff S).mp hSC
      have hSm : ∀ s ∈ S, ∃ m : P.DefinableFact, s = m.bang :=
        (P.isStructuralMultiset_toBase_iff S).mp hSP
      rw [D.contextSupports_singleton_iff] at hαS
      have ha : D.Supports {a} α :=
        (ih hPC' {a}).mpr ((P.supports_atom_iff_derives_of_isExtension hPC' {a} a).mpr (.ax a))
      have hSa : D.Derives (S + {a}) (DefinableFact.bot P) := by
        rw [← toBase_bot, ← hPC'.bot_eq, ← D.supports_bot_iff]
        exact hαS D D.isExtension_refl {a} ha
      have hSaperp : D.Derives S a.perp := by
        have h1 : D.Derives (S + {a.perp.perp}) (DefinableFact.bot P) := by
          simpa using hSa
        exact P.derives_of_raa hPC' h1
      have hSbang : D.Derives S a.perp.bang := by
        refine .rule (P.bangPromRule S a.perp)
          (hPC'.rules_subset (IsPhaseToBaseRule.bangProm S a.perp hSm)) ?_
        intro s hs
        simp only [bangPromRule, List.mem_singleton] at hs
        subst hs
        simpa using hSaperp
      have hqperp : a.quest.perp = a.perp.bang := Subtype.ext (a.1.quest_perp)
      rw [← hqperp] at hSbang
      have hpair : D.Derives ({a.quest.perp} + {a.quest}) D.bot := by
        rw [hPC'.bot_eq, toBase_bot, add_comm]
        exact (P.derives_toBase_pair_perp_bot a.quest).mono hPC'
      have hLq : D.Derives (L + {a.quest.perp}) D.bot := (hL.mono hCD).subs hpair
      have hSL : D.Derives (S + L) D.bot := hSbang.subs hLq
      rw [D.supports_bot_iff]
      exact hSL

/-- Every formula `φ ∈ Form_{P_\mathbb{B}}` is intersupported in `P_\mathbb{B}` with its evaluated
definable fact `⟦φ⟧` (`φ ⊣⊢_{P_\mathbb{B}} ⟦φ⟧`). -/
theorem intersupported_toBase_evalBaseFormula (φ : Formula P.DefinableFact) :
    P.toBase.Intersupported φ (.atom (P.evalBaseFormula φ)) := by
  rw [Base.intersupported_iff]
  intro C hPC L
  exact P.supports_iff_supports_evalBaseFormula φ hPC L

end PhaseModel

end Papers.arxiv_2606_13855
