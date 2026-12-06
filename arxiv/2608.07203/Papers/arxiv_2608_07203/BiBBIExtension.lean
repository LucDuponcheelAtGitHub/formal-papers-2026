module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07203.Defs
public import Papers.arxiv_2608_07203.Embedding
import Papers.arxiv_2608_07203.S4Completeness

/-!
# Extension of the S4 Embedding to BiBBI Logics

This module formalizes Section 6.2 (`main_archive_version.tex`, L931–990) of Daniele Sansoni and
Ranald Clouston, "Embedding Modal Logics into Logics of Bunched Implications"
(`arXiv:2608.07203v1`), extending Boolean bunched implications (`BBI`) with the dual multiplicative
connectives of Brotherston and Villard's `BiBBI` family: multiplicative disjunction $\lor^*$,
co-implication $\backslash^*$, and multiplicative falsum $\bot^*$.

## Main declarations

- `BiBBIFormula`, `BiBBIFormula.imp`, `BiBBIFormula.iff`, `BiBBIFormula.septraction`,
  `BBIFormula.toBiBBI`: syntax of `BiBBI` formulas and canonical inclusion of `BBIFormula`.
- `BiBBIFrame`, `ResourceFrame.toBiBBIFrame`, `BiBBIFormula.Forces`,
  `BiBBIFormula.ValidInModel`, `BiBBIFormula.ValidOnFrame`: relational `BiBBI` frames equipped with
  both monoidal composition and commutative dual composition, canonical diagonal lifting of any
  `ResourceFrame`, and forcing semantics.
- `BiBBIExtDerives`, `BiBBIDerives`, `BiBBIExtDerives.of_propTaut`: the Hilbert system for basic
  `BiBBI` (`BiBBI.b`) with monotonicity of $\lor^*$, residuation between $\backslash^*$ and
  $\lor^*$, and commutativity of $\lor^*$, parameterized by an axiom set `Ax`.
- `toBiBBI`, `biBBIToModal`: the modal embedding $t(-)$ into `BiBBIFormula` and extended reverse
  translation $[-]'$ sending $\alpha \backslash^* \beta \mapsto [\alpha]' \land \neg[\beta]'$,
  $\alpha \lor^* \beta \mapsto [\alpha]' \lor [\beta]'$, and $\bot^* \mapsto \bot$.
- `toBiBBI_sound_ext`, `toBiBBI_sound`, `biBBIToModal_sound_ext`, `biBBIToModal_sound`: soundness
  of $t(-)$ and $[-]'$, together with S4-provability of the reverse-translated Classical BI (`CBI`)
  and `BiBBI` structural axioms.
- `biBBIToModal_toBiBBI_iff_stripModal`, `not_s4_biBBIToModal_toBiBBI_iff`: sharp modal-erasure
  cancellation analysis and counterexample for `biBBIToModal ∘ toBiBBI`.
- `biBBIExtDerives_validInModel`, `forces_toBiBBI_iff`, `toBiBBI_faithful_ext`, `toBiBBI_iff_ext`:
  relational soundness of `BiBBI.b` and full faithfulness of $t(-)$ from `S4 + Ax` into
  `BiBBI.b + t(Ax)` under standard Lean axioms.
- `toBiBBI_sound_insert_of_s4Derives`, `embedding_biBBI_iff_of_validOnRootedPreorder`,
  `not_embedding_biBBI_of_modalDerives_singleton`, `not_embedding_biBBI_faithful_of_s4Derives`:
  valid soundness direction, semantic equivalence criterion, and counterexamples for the
  extra-axiom biconditional in Theorem 6.4.

## Source correspondence

- `main_archive_version.tex` (Section 6.2, L938–966): `BiBBIFormula`, `BiBBIExtDerives`,
  `BiBBIDerives` (`BiBBI.b` rules `R1`–`R3` and commutativity axiom `Ax`).
- `main_archive_version.tex` (Section 6.2, L970–989): `toBiBBI`,
  `biBBIToModal`, `toBiBBI_sound_ext`, `biBBIToModal_sound_ext`, `toBiBBI_faithful_ext`,
  `toBiBBI_iff_ext`, S4-provability of Brotherston–Villard / `CBI` axiom translations, and
  counterexamples for unconstrained `β`.

## Formalization Notes

Theorem 6.4 (`main_archive_version.tex` L970–971) states that if
$\vdash_{\mathbf{S4} + \alpha} [\beta]'$, then $\vdash_{\mathbf{S4} + Ax + [\beta]'} \alpha \iff
\vdash_{\mathbf{BiBBI.b} + t(Ax) + \beta} t(\alpha)$, invoking cancellation of $[-]'$ at L988.
1. Under the literal precondition $\vdash_{\mathbf{S4} + \alpha} [\beta]'$, taking $\alpha = \bot$
   and $\beta = p_0 * \neg p_0$ satisfies $\vdash_{\mathbf{S4} + \bot} [\beta]'$ and
   $\vdash_{\mathbf{S4} + [\beta]'} \bot$, whereas $\nvdash_{\mathbf{BiBBI.b} + \beta} t(\bot)$
   (`not_embedding_biBBI_of_modalDerives_singleton`). Strengthening the precondition to
   $\vdash_{\mathbf{S4}} [\beta]'$ yields the soundness direction
   `toBiBBI_sound_insert_of_s4Derives`.
2. Even under $\vdash_{\mathbf{S4}} [\beta]'$, taking $\alpha = p_0 \to \Box p_0$ and
   $\beta = p_0 \to (\top \mathrel{-\mkern-6mu*} p_0) = t(\alpha)$ satisfies
   $\vdash_{\mathbf{S4}} [\beta]'$ and $\vdash_{\mathbf{BiBBI.b} + \beta} t(\alpha)$, while
   $\nvdash_{\mathbf{S4} + [\beta]'} \alpha$ (`not_embedding_biBBI_faithful_of_s4Derives`), because
   $[t(\alpha)]'$ erases modalities (`biBBIToModal_toBiBBI_iff_stripModal`). Full faithfulness
   holds for all pure modal axiom sets `Ax` (`toBiBBI_iff_ext`) and whenever `β` is valid on rooted
   preorder `BiBBI` frames (`embedding_biBBI_iff_of_validOnRootedPreorder`).
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

section BiBBISyntaxAndSemantics

/-- Formulas of Brotherston–Villard `BiBBI` logics over propositional variable type `K`, extending
`BBI` with multiplicative disjunction $\lor^*$ (`sepDisj`), co-implication $\backslash^*$ (`coImp`),
and multiplicative falsum $\bot^*$ (`unitBot`). -/
inductive BiBBIFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$. -/
  | var (k : K) : BiBBIFormula K
  /-- Additive truth $\top$. -/
  | top : BiBBIFormula K
  /-- Additive falsum $\bot$. -/
  | bot : BiBBIFormula K
  /-- Additive conjunction $\varphi \land \psi$. -/
  | and (φ ψ : BiBBIFormula K) : BiBBIFormula K
  /-- Additive disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : BiBBIFormula K) : BiBBIFormula K
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : BiBBIFormula K) : BiBBIFormula K
  /-- Multiplicative conjunctive unit $I$. -/
  | unitI : BiBBIFormula K
  /-- Separating conjunction $\varphi * \psi$. -/
  | sepConj (φ ψ : BiBBIFormula K) : BiBBIFormula K
  /-- Magic wand $\varphi \mathrel{-\mkern-6mu*} \psi$. -/
  | magicWand (φ ψ : BiBBIFormula K) : BiBBIFormula K
  /-- Multiplicative disjunction $\varphi \lor^* \psi$. -/
  | sepDisj (φ ψ : BiBBIFormula K) : BiBBIFormula K
  /-- Multiplicative co-implication $\varphi \backslash^* \psi$. -/
  | coImp (φ ψ : BiBBIFormula K) : BiBBIFormula K
  /-- Multiplicative falsum constant $\bot^*$. -/
  | unitBot : BiBBIFormula K

namespace BiBBIFormula

/-- Default `BiBBIFormula` constant $\top$. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) : Inhabited (BiBBIFormula K) := ⟨.top⟩

/-- `BiBBIFormula K` has distinct constants $\top \neq \bot$. -/
instance instNontrivial (K : Type u) : Nontrivial (BiBBIFormula K) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {K : Type u}

/-- Derived classical implication $\varphi \to \psi := \neg\varphi \lor \psi$. -/
@[expose, nolint defsWithUnderscore]
def imp (φ ψ : BiBBIFormula K) : BiBBIFormula K := φ.neg.or ψ

/-- Definitional expansion of `BiBBIFormula.imp`. -/
lemma imp_def (φ ψ : BiBBIFormula K) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Derived biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose, nolint defsWithUnderscore]
def iff (φ ψ : BiBBIFormula K) : BiBBIFormula K := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `BiBBIFormula.iff`. -/
lemma iff_def (φ ψ : BiBBIFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Septraction
$\varphi \mathrel{-\!\!\circledast} \psi := \neg(\varphi \mathrel{-\mkern-6mu*} \neg\psi)$. -/
@[expose, nolint defsWithUnderscore]
def septraction (φ ψ : BiBBIFormula K) : BiBBIFormula K := (φ.magicWand ψ.neg).neg

/-- Definitional expansion of `BiBBIFormula.septraction`. -/
lemma septraction_def (φ ψ : BiBBIFormula K) :
    φ.septraction ψ = (φ.magicWand ψ.neg).neg := rfl

/-- Finite additive conjunction of a list of `BiBBIFormula`s, defaulting to $\top$ on `[]`. -/
@[expose, nolint defsWithUnderscore]
def conjList : List (BiBBIFormula K) → BiBBIFormula K
  | [] => .top
  | φ :: tl => .and φ (conjList tl)

/-- Definitional expansion of `BiBBIFormula.conjList`. -/
lemma conjList_def (l : List (BiBBIFormula K)) :
    conjList l = match l with | [] => .top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

/-- Empty list conjunction equals $\top$. -/
@[simp] lemma conjList_nil : conjList ([] : List (BiBBIFormula K)) = .top := rfl

/-- Cons clause for `BiBBIFormula.conjList`. -/
@[simp] lemma conjList_cons (φ : BiBBIFormula K) (l : List (BiBBIFormula K)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

end BiBBIFormula

/-- Canonical syntactic inclusion of `BBIFormula K` into `BiBBIFormula K`. -/
@[expose, nolint defsWithUnderscore]
def BBIFormula.toBiBBI {K : Type u} : BBIFormula K → BiBBIFormula K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (toBiBBI φ).and (toBiBBI ψ)
  | .or φ ψ => (toBiBBI φ).or (toBiBBI ψ)
  | .neg φ => (toBiBBI φ).neg
  | .unitI => .unitI
  | .sepConj φ ψ => (toBiBBI φ).sepConj (toBiBBI ψ)
  | .magicWand φ ψ => (toBiBBI φ).magicWand (toBiBBI ψ)

namespace BBIFormula

variable {K : Type u}

/-- Definitional expansion of `BBIFormula.toBiBBI`. -/
lemma toBiBBI_def (φ : BBIFormula K) :
    φ.toBiBBI = match φ with
      | .var k => .var k
      | .top => .top
      | .bot => .bot
      | .and ψ χ => ψ.toBiBBI.and χ.toBiBBI
      | .or ψ χ => ψ.toBiBBI.or χ.toBiBBI
      | .neg ψ => ψ.toBiBBI.neg
      | .unitI => .unitI
      | .sepConj ψ χ => ψ.toBiBBI.sepConj χ.toBiBBI
      | .magicWand ψ χ => ψ.toBiBBI.magicWand χ.toBiBBI := by
  cases φ <;> rfl

/-- `BBIFormula.toBiBBI` on propositional variables. -/
@[simp] lemma toBiBBI_var (k : K) : (BBIFormula.var k).toBiBBI = .var k := rfl

/-- `BBIFormula.toBiBBI` on $\top$. -/
@[simp] lemma toBiBBI_top : (BBIFormula.top : BBIFormula K).toBiBBI = .top := rfl

/-- `BBIFormula.toBiBBI` on $\bot$. -/
@[simp] lemma toBiBBI_bot : (BBIFormula.bot : BBIFormula K).toBiBBI = .bot := rfl

/-- `BBIFormula.toBiBBI` on conjunction. -/
@[simp] lemma toBiBBI_and (φ ψ : BBIFormula K) :
    (φ.and ψ).toBiBBI = φ.toBiBBI.and ψ.toBiBBI := rfl

/-- `BBIFormula.toBiBBI` on disjunction. -/
@[simp] lemma toBiBBI_or (φ ψ : BBIFormula K) :
    (φ.or ψ).toBiBBI = φ.toBiBBI.or ψ.toBiBBI := rfl

/-- `BBIFormula.toBiBBI` on negation. -/
@[simp] lemma toBiBBI_neg (φ : BBIFormula K) : φ.neg.toBiBBI = φ.toBiBBI.neg := rfl

/-- `BBIFormula.toBiBBI` on multiplicative unit $I$. -/
@[simp] lemma toBiBBI_unitI : (BBIFormula.unitI : BBIFormula K).toBiBBI = .unitI := rfl

/-- `BBIFormula.toBiBBI` on separating conjunction. -/
@[simp] lemma toBiBBI_sepConj (φ ψ : BBIFormula K) :
    (φ.sepConj ψ).toBiBBI = φ.toBiBBI.sepConj ψ.toBiBBI := rfl

/-- `BBIFormula.toBiBBI` on magic wand. -/
@[simp] lemma toBiBBI_magicWand (φ ψ : BBIFormula K) :
    (φ.magicWand ψ).toBiBBI = φ.toBiBBI.magicWand ψ.toBiBBI := rfl

/-- `BBIFormula.toBiBBI` preserves material implication. -/
@[simp] lemma toBiBBI_imp (φ ψ : BBIFormula K) :
    (φ.imp ψ).toBiBBI = φ.toBiBBI.imp ψ.toBiBBI := rfl

/-- `BBIFormula.toBiBBI` preserves biconditionals. -/
@[simp] lemma toBiBBI_iff (φ ψ : BBIFormula K) :
    (φ.iff ψ).toBiBBI = φ.toBiBBI.iff ψ.toBiBBI := rfl

/-- `BBIFormula.toBiBBI` preserves septraction. -/
@[simp] lemma toBiBBI_septraction (φ ψ : BBIFormula K) :
    (φ.septraction ψ).toBiBBI = φ.toBiBBI.septraction ψ.toBiBBI := rfl

end BBIFormula

/-- A relational `BiBBI.b` frame extending a `ResourceFrame` with a commutative dual ternary
relation `coRel` (interpreting $\lor^*$ and its residual $\backslash^*$) and a dual falsum set
`unitBotSet` (interpreting $\bot^*$). -/
@[ext] structure BiBBIFrame (M : Type w) extends ResourceFrame M where
  /-- Set-valued dual ternary relation $r \in \mathrm{coRelSet}(r_1, r_2)$ interpreting $\lor^*$ and
  $\backslash^*$. -/
  coRelSet : M → M → Set M
  /-- Commutativity of the dual relation in its first two arguments. -/
  coCommutativity_mem : ∀ r₁ r₂ r : M, r ∈ coRelSet r₁ r₂ ↔ r ∈ coRelSet r₂ r₁
  /-- Worlds forcing the multiplicative falsum constant $\bot^*$. -/
  unitBotSet : Set M

namespace BiBBIFrame

attribute [nolint defsWithUnderscore] BiBBIFrame.coRelSet BiBBIFrame.unitBotSet

/-- Dual ternary relation $r_1, r_2 \triangleleft r$ interpreting $\lor^*$ and $\backslash^*$. -/
@[expose, nolint defsWithUnderscore]
def coRel {M : Type w} (F : BiBBIFrame M) (r₁ r₂ r : M) : Prop :=
  r ∈ F.coRelSet r₁ r₂

/-- Definitional expansion of `BiBBIFrame.coRel`. -/
lemma coRel_def {M : Type w} (F : BiBBIFrame M) (r₁ r₂ r : M) :
    F.coRel r₁ r₂ r = (r ∈ F.coRelSet r₁ r₂) := rfl

/-- Commutativity of the dual relation in its first two arguments. -/
theorem coCommutativity {M : Type w} (F : BiBBIFrame M) (r₁ r₂ r : M) :
    F.coRel r₁ r₂ r ↔ F.coRel r₂ r₁ r :=
  F.coCommutativity_mem r₁ r₂ r

end BiBBIFrame

/-- Canonical `BiBBIFrame` induced by any `ResourceFrame`, equipping it with the diagonal dual
relation `coRel r₁ r₂ r := r₁ = r ∧ r₂ = r` and empty `unitBotSet`. -/
@[expose, nolint defsWithUnderscore]
def ResourceFrame.toBiBBIFrame {M : Type w} (F : ResourceFrame M) : BiBBIFrame M where
  toResourceFrame := F
  coRelSet r₁ r₂ := { r | r₁ = r ∧ r₂ = r }
  coCommutativity_mem _ _ _ := and_comm
  unitBotSet := ∅

/-- Underlying `ResourceFrame` of `F.toBiBBIFrame` is `F`. -/
@[simp] lemma ResourceFrame.toBiBBIFrame_toResourceFrame {M : Type w} (F : ResourceFrame M) :
    F.toBiBBIFrame.toResourceFrame = F := rfl

/-- Dual relation of `F.toBiBBIFrame` is diagonal equality. -/
@[simp] lemma ResourceFrame.toBiBBIFrame_coRel {M : Type w} (F : ResourceFrame M)
    (r₁ r₂ r : M) : F.toBiBBIFrame.coRel r₁ r₂ r ↔ r₁ = r ∧ r₂ = r :=
  @Iff.rfl (F.toBiBBIFrame.coRel r₁ r₂ r)

/-- Dual falsum set of `F.toBiBBIFrame` is empty. -/
@[simp] lemma ResourceFrame.toBiBBIFrame_unitBotSet {M : Type w} (F : ResourceFrame M) :
    F.toBiBBIFrame.unitBotSet = ∅ := rfl

namespace BiBBIFormula

variable {K : Type u} {M : Type w}

/-- Forcing relation $r \Vdash \varphi$ in a relational `BiBBI` model `(F, v)`. -/
@[expose, nolint defsWithUnderscore]
def Forces (F : BiBBIFrame M) (v : K → Set M) : M → BiBBIFormula K → Prop
  | r, .var k => r ∈ v k
  | _, .top => True
  | _, .bot => False
  | r, .and φ ψ => φ.Forces F v r ∧ ψ.Forces F v r
  | r, .or φ ψ => φ.Forces F v r ∨ ψ.Forces F v r
  | r, .neg φ => ¬ φ.Forces F v r
  | r, .unitI => r = F.e
  | r, .sepConj φ ψ => ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v r₁ ∧ ψ.Forces F v r₂
  | r, .magicWand φ ψ => ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v r₁ → ψ.Forces F v r₂
  | r, .sepDisj φ ψ => ∀ r₁ r₂ : M, F.coRel r₁ r₂ r → φ.Forces F v r₁ ∨ ψ.Forces F v r₂
  | r, .coImp φ ψ => ∃ r₁ r₂ : M, F.coRel r₂ r r₁ ∧ φ.Forces F v r₁ ∧ ¬ ψ.Forces F v r₂
  | r, .unitBot => r ∈ F.unitBotSet

/-- Definitional expansion of `BiBBIFormula.Forces`. -/
lemma forces_def (F : BiBBIFrame M) (v : K → Set M) (r : M) (φ : BiBBIFormula K) :
    φ.Forces F v r = match φ with
      | .var k => r ∈ v k
      | .top => True
      | .bot => False
      | .and ψ χ => ψ.Forces F v r ∧ χ.Forces F v r
      | .or ψ χ => ψ.Forces F v r ∨ χ.Forces F v r
      | .neg ψ => ¬ ψ.Forces F v r
      | .unitI => r = F.e
      | .sepConj ψ χ => ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ ψ.Forces F v r₁ ∧ χ.Forces F v r₂
      | .magicWand ψ χ => ∀ r₁ r₂ : M, F.rel r r₁ r₂ → ψ.Forces F v r₁ → χ.Forces F v r₂
      | .sepDisj ψ χ => ∀ r₁ r₂ : M, F.coRel r₁ r₂ r → ψ.Forces F v r₁ ∨ χ.Forces F v r₂
      | .coImp ψ χ => ∃ r₁ r₂ : M, F.coRel r₂ r r₁ ∧ ψ.Forces F v r₁ ∧ ¬ χ.Forces F v r₂
      | .unitBot => r ∈ F.unitBotSet :=
  (by cases φ <;> rfl : φ.Forces F v r = _)

/-- Forcing clause for propositional variables. -/
@[simp] lemma forces_var (F : BiBBIFrame M) (v : K → Set M) (r : M) (k : K) :
    (var k).Forces F v r ↔ r ∈ v k :=
  @Iff.rfl ((var k).Forces F v r)

/-- Forcing clause for $\top$. -/
@[simp] lemma forces_top (F : BiBBIFrame M) (v : K → Set M) (r : M) :
    (top : BiBBIFormula K).Forces F v r :=
  (trivial : (top : BiBBIFormula K).Forces F v r)

/-- Forcing clause for $\bot$. -/
@[simp] lemma forces_bot (F : BiBBIFrame M) (v : K → Set M) (r : M) :
    ¬ (bot : BiBBIFormula K).Forces F v r :=
  (id : ¬ (bot : BiBBIFormula K).Forces F v r)

/-- Forcing clause for conjunction. -/
@[simp] lemma forces_and (F : BiBBIFrame M) (v : K → Set M) (r : M) (φ ψ : BiBBIFormula K) :
    (φ.and ψ).Forces F v r ↔ φ.Forces F v r ∧ ψ.Forces F v r :=
  @Iff.rfl ((φ.and ψ).Forces F v r)

/-- Forcing clause for disjunction. -/
@[simp] lemma forces_or (F : BiBBIFrame M) (v : K → Set M) (r : M) (φ ψ : BiBBIFormula K) :
    (φ.or ψ).Forces F v r ↔ φ.Forces F v r ∨ ψ.Forces F v r :=
  @Iff.rfl ((φ.or ψ).Forces F v r)

/-- Forcing clause for negation. -/
@[simp] lemma forces_neg (F : BiBBIFrame M) (v : K → Set M) (r : M) (φ : BiBBIFormula K) :
    φ.neg.Forces F v r ↔ ¬ φ.Forces F v r :=
  @Iff.rfl (φ.neg.Forces F v r)

/-- Forcing clause for multiplicative unit $I$. -/
@[simp] lemma forces_unitI (F : BiBBIFrame M) (v : K → Set M) (r : M) :
    (unitI : BiBBIFormula K).Forces F v r ↔ r = F.e :=
  @Iff.rfl ((unitI : BiBBIFormula K).Forces F v r)

/-- Forcing clause for separating conjunction. -/
@[simp] lemma forces_sepConj (F : BiBBIFrame M) (v : K → Set M) (r : M)
    (φ ψ : BiBBIFormula K) :
    (φ.sepConj ψ).Forces F v r ↔
      ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v r₁ ∧ ψ.Forces F v r₂ :=
  @Iff.rfl ((φ.sepConj ψ).Forces F v r)

/-- Forcing clause for magic wand. -/
@[simp] lemma forces_magicWand (F : BiBBIFrame M) (v : K → Set M) (r : M)
    (φ ψ : BiBBIFormula K) :
    (φ.magicWand ψ).Forces F v r ↔
      ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v r₁ → ψ.Forces F v r₂ :=
  @Iff.rfl ((φ.magicWand ψ).Forces F v r)

/-- Forcing clause for multiplicative disjunction $\lor^*$. -/
@[simp] lemma forces_sepDisj (F : BiBBIFrame M) (v : K → Set M) (r : M)
    (φ ψ : BiBBIFormula K) :
    (φ.sepDisj ψ).Forces F v r ↔
      ∀ r₁ r₂ : M, F.coRel r₁ r₂ r → φ.Forces F v r₁ ∨ ψ.Forces F v r₂ :=
  @Iff.rfl ((φ.sepDisj ψ).Forces F v r)

/-- Forcing clause for co-implication $\backslash^*$. -/
@[simp] lemma forces_coImp (F : BiBBIFrame M) (v : K → Set M) (r : M)
    (φ ψ : BiBBIFormula K) :
    (φ.coImp ψ).Forces F v r ↔
      ∃ r₁ r₂ : M, F.coRel r₂ r r₁ ∧ φ.Forces F v r₁ ∧ ¬ ψ.Forces F v r₂ :=
  @Iff.rfl ((φ.coImp ψ).Forces F v r)

/-- Forcing clause for multiplicative falsum $\bot^*$. -/
@[simp] lemma forces_unitBot (F : BiBBIFrame M) (v : K → Set M) (r : M) :
    (unitBot : BiBBIFormula K).Forces F v r ↔ r ∈ F.unitBotSet :=
  @Iff.rfl ((unitBot : BiBBIFormula K).Forces F v r)

/-- On `F.toBiBBIFrame`, $\varphi \lor^* \psi$ reduces to additive disjunction. -/
theorem forces_toBiBBIFrame_sepDisj (F : ResourceFrame M) (v : K → Set M) (r : M)
    (φ ψ : BiBBIFormula K) :
    (φ.sepDisj ψ).Forces F.toBiBBIFrame v r ↔
      φ.Forces F.toBiBBIFrame v r ∨ ψ.Forces F.toBiBBIFrame v r := by
  rw [forces_sepDisj]
  refine ⟨fun h ↦ h r r ⟨rfl, rfl⟩, ?_⟩
  rintro h _ _ ⟨rfl, rfl⟩
  exact h

/-- On `F.toBiBBIFrame`, $\varphi \backslash^* \psi$ reduces to $\varphi \land \neg\psi$. -/
theorem forces_toBiBBIFrame_coImp (F : ResourceFrame M) (v : K → Set M) (r : M)
    (φ ψ : BiBBIFormula K) :
    (φ.coImp ψ).Forces F.toBiBBIFrame v r ↔
      φ.Forces F.toBiBBIFrame v r ∧ ¬ ψ.Forces F.toBiBBIFrame v r := by
  rw [forces_coImp]
  refine ⟨?_, fun ⟨hφ, hψ⟩ ↦ ⟨r, r, ⟨rfl, rfl⟩, hφ, hψ⟩⟩
  rintro ⟨_, _, ⟨rfl, rfl⟩, hφ, hψ⟩
  exact ⟨hφ, hψ⟩

/-- On `F.toBiBBIFrame`, $\bot^*$ is never forced. -/
theorem forces_toBiBBIFrame_unitBot (F : ResourceFrame M) (v : K → Set M) (r : M) :
    ¬ (unitBot : BiBBIFormula K).Forces F.toBiBBIFrame v r :=
  (id : ¬ (unitBot : BiBBIFormula K).Forces F.toBiBBIFrame v r)

/-- Forcing clause for classical implication. -/
@[simp] theorem forces_imp (F : BiBBIFrame M) (v : K → Set M) (r : M) (φ ψ : BiBBIFormula K) :
    (φ.imp ψ).Forces F v r ↔ (φ.Forces F v r → ψ.Forces F v r) := by
  simp only [imp_def, forces_or F, forces_neg F, imp_iff_not_or]

/-- Forcing clause for biconditional. -/
@[simp] theorem forces_iff (F : BiBBIFrame M) (v : K → Set M) (r : M) (φ ψ : BiBBIFormula K) :
    (φ.iff ψ).Forces F v r ↔ (φ.Forces F v r ↔ ψ.Forces F v r) := by
  simp only [iff_def, forces_and F, forces_imp F]
  exact iff_iff_implies_and_implies.symm

/-- Forcing clause for septraction. -/
@[simp] theorem forces_septraction (F : BiBBIFrame M) (v : K → Set M) (r : M)
    (φ ψ : BiBBIFormula K) :
    (φ.septraction ψ).Forces F v r ↔
      ∃ r₁ r₂ : M, F.rel r r₁ r₂ ∧ φ.Forces F v r₁ ∧ ψ.Forces F v r₂ := by
  simp only [septraction_def, forces_neg F, forces_magicWand F]
  push Not
  rfl

/-- Model validity $(F, v) \models \varphi$: $r \Vdash \varphi$ for every $r \in M$. -/
@[expose, nolint defsWithUnderscore]
def ValidInModel (F : BiBBIFrame M) (v : K → Set M) (φ : BiBBIFormula K) : Prop :=
  ∀ r : M, φ.Forces F v r

/-- Definitional expansion of `BiBBIFormula.ValidInModel`. -/
lemma validInModel_def (F : BiBBIFrame M) (v : K → Set M) (φ : BiBBIFormula K) :
    φ.ValidInModel F v = ∀ r : M, φ.Forces F v r := rfl

/-- Unfolding characterization of `BiBBIFormula.ValidInModel`. -/
@[simp] theorem validInModel_iff {F : BiBBIFrame M} {v : K → Set M} {φ : BiBBIFormula K} :
    φ.ValidInModel F v ↔ ∀ r : M, φ.Forces F v r := Iff.rfl

/-- Frame validity $F \models \varphi$: $(F, v) \models \varphi$ for every valuation `v`. -/
@[expose, nolint defsWithUnderscore]
def ValidOnFrame (F : BiBBIFrame M) (φ : BiBBIFormula K) : Prop :=
  ∀ v : K → Set M, φ.ValidInModel F v

/-- Definitional expansion of `BiBBIFormula.ValidOnFrame`. -/
lemma validOnFrame_def (F : BiBBIFrame M) (φ : BiBBIFormula K) :
    φ.ValidOnFrame F = ∀ v : K → Set M, φ.ValidInModel F v := rfl

/-- Unfolding characterization of `BiBBIFormula.ValidOnFrame`. -/
@[simp] theorem validOnFrame_iff {F : BiBBIFrame M} {φ : BiBBIFormula K} :
    φ.ValidOnFrame F ↔ ∀ (v : K → Set M) (r : M), φ.Forces F v r := Iff.rfl

end BiBBIFormula

/-- Inclusion `BBIFormula.toBiBBI` preserves forcing on the underlying `ResourceFrame` of any
`BiBBIFrame`. -/
@[simp] theorem BBIFormula.forces_toBiBBI_iff {K : Type u} {M : Type w} (F : BiBBIFrame M)
    (v : K → Set M) (r : M) (φ : BBIFormula K) :
    φ.toBiBBI.Forces F v r ↔ φ.Forces F.toResourceFrame v r := by
  induction φ generalizing r with
  | var k => exact @Iff.rfl ((BBIFormula.var k).toBiBBI.Forces F v r)
  | top => exact @Iff.rfl ((BBIFormula.top : BBIFormula K).toBiBBI.Forces F v r)
  | bot => exact @Iff.rfl ((BBIFormula.bot : BBIFormula K).toBiBBI.Forces F v r)
  | and ψ χ ihψ ihχ => simp [ihψ r, ihχ r]
  | or ψ χ ihψ ihχ => simp [ihψ r, ihχ r]
  | neg ψ ih => simp [ih r]
  | unitI => exact @Iff.rfl ((BBIFormula.unitI : BBIFormula K).toBiBBI.Forces F v r)
  | sepConj ψ χ ihψ ihχ =>
    simp only [toBiBBI_sepConj, BiBBIFormula.forces_sepConj, BBIFormula.forces_sepConj]
    exact exists_congr fun r₁ ↦ exists_congr fun r₂ ↦ and_congr_right fun _ ↦
      and_congr (ihψ r₁) (ihχ r₂)
  | magicWand ψ χ ihψ ihχ =>
    simp only [toBiBBI_magicWand, BiBBIFormula.forces_magicWand, BBIFormula.forces_magicWand]
    exact forall_congr' fun r₁ ↦ forall_congr' fun r₂ ↦ imp_congr_right fun _ ↦
      imp_congr (ihψ r₁) (ihχ r₂)

end BiBBISyntaxAndSemantics

section BiBBIHilbertAndTranslations

/-- Hilbert derivability in Brotherston–Villard basic `BiBBI` (`BiBBI.b`) extended with an axiom
set `Ax`, adding monotonicity of $\lor^*$, residuation between $\backslash^*$ and $\lor^*$, and
commutativity of $\lor^*$ to `BBI`. -/
inductive BiBBIExtDerives {K : Type u} (Ax : Set (BiBBIFormula K)) : BiBBIFormula K → Prop
  | cpc {φ : BiBBIFormula K} :
      ClassicalAxiom .top .bot .neg .and .or φ → BiBBIExtDerives Ax φ
  | ax_mem {φ : BiBBIFormula K} : φ ∈ Ax → BiBBIExtDerives Ax φ
  | b1 (φ : BiBBIFormula K) : BiBBIExtDerives Ax (φ.imp (.sepConj .unitI φ))
  | b2 (φ : BiBBIFormula K) : BiBBIExtDerives Ax ((BiBBIFormula.sepConj .unitI φ).imp φ)
  | b3 (φ ψ : BiBBIFormula K) : BiBBIExtDerives Ax ((φ.sepConj ψ).imp (ψ.sepConj φ))
  | b4 (φ ψ χ : BiBBIFormula K) :
      BiBBIExtDerives Ax ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  | mp {φ ψ : BiBBIFormula K} :
      BiBBIExtDerives Ax (φ.imp ψ) → BiBBIExtDerives Ax φ → BiBBIExtDerives Ax ψ
  | wand1 {α β γ : BiBBIFormula K} :
      BiBBIExtDerives Ax (α.imp (β.magicWand γ)) → BiBBIExtDerives Ax ((α.sepConj β).imp γ)
  | wand2 {α β γ : BiBBIFormula K} :
      BiBBIExtDerives Ax ((α.sepConj β).imp γ) → BiBBIExtDerives Ax (α.imp (β.magicWand γ))
  | sep_mono {α β γ δ : BiBBIFormula K} :
      BiBBIExtDerives Ax (α.imp γ) → BiBBIExtDerives Ax (β.imp δ) →
        BiBBIExtDerives Ax ((α.sepConj β).imp (γ.sepConj δ))
  | sepDisj_mono {α β γ δ : BiBBIFormula K} :
      BiBBIExtDerives Ax (α.imp γ) → BiBBIExtDerives Ax (β.imp δ) →
        BiBBIExtDerives Ax ((α.sepDisj β).imp (γ.sepDisj δ))
  | resid1 {α β γ : BiBBIFormula K} :
      BiBBIExtDerives Ax (α.imp (β.sepDisj γ)) → BiBBIExtDerives Ax ((α.coImp β).imp γ)
  | resid2 {α β γ : BiBBIFormula K} :
      BiBBIExtDerives Ax ((α.coImp β).imp γ) → BiBBIExtDerives Ax (α.imp (β.sepDisj γ))
  | sepDisj_comm (α β : BiBBIFormula K) :
      BiBBIExtDerives Ax ((α.sepDisj β).imp (β.sepDisj α))

/-- Derivability in base `BiBBI.b` ($\vdash_{\mathbf{BiBBI.b}} \varphi$). -/
@[nolint defsWithUnderscore]
abbrev BiBBIDerives {K : Type u} (φ : BiBBIFormula K) : Prop :=
  BiBBIExtDerives (∅ : Set (BiBBIFormula K)) φ

namespace BiBBIExtDerives

variable {K : Type u} {Ax Ax₁ Ax₂ : Set (BiBBIFormula K)}

/-- Monotonicity of `BiBBIExtDerives` under extension of the axiom set. -/
theorem mono (hsub : Ax₁ ⊆ Ax₂) {φ : BiBBIFormula K} (h : BiBBIExtDerives Ax₁ φ) :
    BiBBIExtDerives Ax₂ φ := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact .ax_mem (hsub hm)
  | b1 φ => exact .b1 φ
  | b2 φ => exact .b2 φ
  | b3 φ ψ => exact .b3 φ ψ
  | b4 φ ψ χ => exact .b4 φ ψ χ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2
  | sepDisj_mono _ _ ih1 ih2 => exact .sepDisj_mono ih1 ih2
  | resid1 _ ih => exact .resid1 ih
  | resid2 _ ih => exact .resid2 ih
  | sepDisj_comm α β => exact .sepDisj_comm α β

/-- Embedding of `CPCProof` derivations into `BiBBIExtDerives Ax`. -/
theorem of_cpc {φ : BiBBIFormula K}
    (h : CPCProof .top .bot .neg .and .or φ) : BiBBIExtDerives Ax φ := by
  induction h with
  | ax ha => exact .cpc ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Structural embedding of a `BiBBIFormula` as a `PropForm (BiBBIFormula K)` treating atoms and
all multiplicative operators as opaque propositional atoms. -/
@[expose, nolint defsWithUnderscore]
def toPropForm : BiBBIFormula K → PropForm (BiBBIFormula K)
  | .top => .top
  | .bot => .bot
  | .neg φ => (toPropForm φ).neg
  | .and φ ψ => (toPropForm φ).and (toPropForm ψ)
  | .or φ ψ => (toPropForm φ).or (toPropForm ψ)
  | φ => .var φ

/-- Definitional expansion of `BiBBIExtDerives.toPropForm`. -/
lemma toPropForm_def (φ : BiBBIFormula K) :
    toPropForm φ = match φ with
      | .top => .top
      | .bot => .bot
      | .neg ψ => (toPropForm ψ).neg
      | .and ψ χ => (toPropForm ψ).and (toPropForm χ)
      | .or ψ χ => (toPropForm ψ).or (toPropForm χ)
      | ψ => .var ψ := by
  cases φ <;> rfl

/-- Boolean evaluation of `toPropForm` on `.top`. -/
@[simp] lemma eval_toPropForm_top (v : BiBBIFormula K → Bool) :
    (toPropForm (.top : BiBBIFormula K)).eval v = true := rfl

/-- Boolean evaluation of `toPropForm` on `.bot`. -/
@[simp] lemma eval_toPropForm_bot (v : BiBBIFormula K → Bool) :
    (toPropForm (.bot : BiBBIFormula K)).eval v = false := rfl

/-- Boolean evaluation of `toPropForm` on `.neg`. -/
@[simp] lemma eval_toPropForm_neg (v : BiBBIFormula K → Bool) (φ : BiBBIFormula K) :
    (toPropForm φ.neg).eval v = !(toPropForm φ).eval v := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `.and`. -/
@[simp] lemma eval_toPropForm_and (v : BiBBIFormula K → Bool) (φ ψ : BiBBIFormula K) :
    (toPropForm (φ.and ψ)).eval v = ((toPropForm φ).eval v && (toPropForm ψ).eval v) := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `.or`. -/
@[simp] lemma eval_toPropForm_or (v : BiBBIFormula K → Bool) (φ ψ : BiBBIFormula K) :
    (toPropForm (φ.or ψ)).eval v = ((toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `BiBBIFormula.imp`. -/
@[simp] lemma eval_toPropForm_imp (v : BiBBIFormula K → Bool) (φ ψ : BiBBIFormula K) :
    (toPropForm (φ.imp ψ)).eval v = (!(toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm, BiBBIFormula.imp_def]

/-- Boolean evaluation of `toPropForm` on `BiBBIFormula.iff`. -/
@[simp] lemma eval_toPropForm_iff (v : BiBBIFormula K → Bool) (φ ψ : BiBBIFormula K) :
    (toPropForm (φ.iff ψ)).eval v =
      ((!(toPropForm φ).eval v || (toPropForm ψ).eval v) &&
        (!(toPropForm ψ).eval v || (toPropForm φ).eval v)) := by
  simp [toPropForm, BiBBIFormula.iff_def, BiBBIFormula.imp_def]

private lemma equiv_embed_toPropForm (φ : BiBBIFormula K) :
    CPCProof (.top : BiBBIFormula K) .bot .neg .and .or
      (BiBBIFormula.and (BiBBIFormula.or (BiBBIFormula.neg φ)
          (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
        (BiBBIFormula.or (BiBBIFormula.neg (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
          φ)) := by
  induction φ with
  | var k => exact CPCProof.iff_refl (BiBBIFormula.var k)
  | top => exact CPCProof.top_equiv_propForm
  | bot => exact CPCProof.iff_refl BiBBIFormula.bot
  | neg φ ih =>
    have h1 := CPCProof.neg_cong ih
    have h2 : CPCProof (.top : BiBBIFormula K) .bot .neg .and .or _ :=
      CPCProof.neg_equiv_propForm (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm φ.neg) =
        CPCProof.embedPropForm .bot .neg .or
          (.neg (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))) := by
      simp [toPropForm, PropForm.neg_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | and φ ψ ihφ ihψ =>
    have h1 := CPCProof.and_cong ihφ ihψ
    have h2 : CPCProof (.top : BiBBIFormula K) .bot .neg .and .or _ :=
      CPCProof.and_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.and ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).and
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.and_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | or φ ψ ihφ ihψ =>
    have h1 := CPCProof.or_cong ihφ ihψ
    have h2 : CPCProof (.top : BiBBIFormula K) .bot .neg .and .or _ :=
      CPCProof.or_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.or ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).or
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.or_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | unitI => exact CPCProof.iff_refl BiBBIFormula.unitI
  | sepConj φ ψ => exact CPCProof.iff_refl (φ.sepConj ψ)
  | magicWand φ ψ => exact CPCProof.iff_refl (φ.magicWand ψ)
  | sepDisj φ ψ => exact CPCProof.iff_refl (φ.sepDisj ψ)
  | coImp φ ψ => exact CPCProof.iff_refl (φ.coImp ψ)
  | unitBot => exact CPCProof.iff_refl BiBBIFormula.unitBot

/-- Any `BiBBIFormula` whose propositional skeleton `toPropForm φ` is a Boolean tautology is
derivable in `BiBBIExtDerives Ax`. -/
theorem of_propTaut {φ : BiBBIFormula K}
    (hp : ∀ v : BiBBIFormula K → Bool, (toPropForm φ).eval v = true) :
    BiBBIExtDerives Ax φ :=
  of_cpc (CPCProof.of_propForm_equiv (equiv_embed_toPropForm φ) (fun v _ ↦ hp v))

/-- Derivation of $\top$ in `BiBBIExtDerives Ax`. -/
theorem top_intro : BiBBIExtDerives Ax (.top : BiBBIFormula K) := .cpc .top_intro

/-- Reflexivity of classical implication $\varphi \to \varphi$ in `BiBBIExtDerives Ax`. -/
theorem id_imp (φ : BiBBIFormula K) : BiBBIExtDerives Ax (φ.imp φ) :=
  of_propTaut (fun _ ↦ by simp)

/-- Transitivity of classical implication in `BiBBIExtDerives Ax`. -/
theorem imp_trans {φ ψ χ : BiBBIFormula K}
    (h1 : BiBBIExtDerives Ax (φ.imp ψ)) (h2 : BiBBIExtDerives Ax (ψ.imp χ)) :
    BiBBIExtDerives Ax (φ.imp χ) := by
  have step : BiBBIExtDerives Ax ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Reflexivity of biconditional provability in `BiBBIExtDerives Ax`. -/
theorem iff_refl (φ : BiBBIFormula K) : BiBBIExtDerives Ax (φ.iff φ) :=
  of_propTaut (fun _ ↦ by simp)

/-- Introduction rule for `BiBBIFormula.iff` from both implications in `BiBBIExtDerives Ax`. -/
theorem iff_intro {φ ψ : BiBBIFormula K}
    (h1 : BiBBIExtDerives Ax (φ.imp ψ)) (h2 : BiBBIExtDerives Ax (ψ.imp φ)) :
    BiBBIExtDerives Ax (φ.iff ψ) := by
  have step : BiBBIExtDerives Ax ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

end BiBBIExtDerives

private lemma classicalAxiom_bbi_toBiBBI {K : Type u} {φ : BBIFormula K}
    (h : ClassicalAxiom .top .bot .neg .and .or φ) :
    ClassicalAxiom .top .bot .neg .and .or φ.toBiBBI := by
  cases h with
  | k ψ χ => exact .k ψ.toBiBBI χ.toBiBBI
  | s ψ χ δ => exact .s ψ.toBiBBI χ.toBiBBI δ.toBiBBI
  | dne ψ => exact .dne ψ.toBiBBI
  | top_intro => exact .top_intro
  | bot_elim ψ => exact .bot_elim ψ.toBiBBI
  | and_intro ψ χ => exact .and_intro ψ.toBiBBI χ.toBiBBI
  | and_left ψ χ => exact .and_left ψ.toBiBBI χ.toBiBBI
  | and_right ψ χ => exact .and_right ψ.toBiBBI χ.toBiBBI
  | or_left ψ χ => exact .or_left ψ.toBiBBI χ.toBiBBI
  | or_right ψ χ => exact .or_right ψ.toBiBBI χ.toBiBBI
  | or_elim ψ χ δ => exact .or_elim ψ.toBiBBI χ.toBiBBI δ.toBiBBI
  | neg_imp ψ => exact .neg_imp ψ.toBiBBI
  | imp_neg ψ => exact .imp_neg ψ.toBiBBI

/-- Every `BBIExtDerives Ax` derivation lifts along `BBIFormula.toBiBBI` into `BiBBIExtDerives`. -/
theorem BBIFormula.toBiBBI_sound_ext {K : Type u} {Ax : Set (BBIFormula K)} {φ : BBIFormula K}
    (h : BBIExtDerives Ax φ) : BiBBIExtDerives (BBIFormula.toBiBBI '' Ax) φ.toBiBBI := by
  induction h with
  | cpc hc => exact .cpc (classicalAxiom_bbi_toBiBBI hc)
  | ax_mem hm => exact .ax_mem (Set.mem_image_of_mem BBIFormula.toBiBBI hm)
  | b1 ψ => exact .b1 ψ.toBiBBI
  | b2 ψ => exact .b2 ψ.toBiBBI
  | b3 ψ χ => exact .b3 ψ.toBiBBI χ.toBiBBI
  | b4 ψ χ δ => exact .b4 ψ.toBiBBI χ.toBiBBI δ.toBiBBI
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2

/-- Embedding translation $t(-)$ from `ModalFormula K` into `BiBBIFormula K`. -/
@[expose, nolint defsWithUnderscore]
def toBiBBI {K : Type u} : ModalFormula K → BiBBIFormula K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (toBiBBI φ).and (toBiBBI ψ)
  | .or φ ψ => (toBiBBI φ).or (toBiBBI ψ)
  | .neg φ => (toBiBBI φ).neg
  | .box φ => BiBBIFormula.magicWand .top (toBiBBI φ)
  | .dia φ => BiBBIFormula.septraction .top (toBiBBI φ)

/-- Definitional expansion of `toBiBBI`. -/
lemma toBiBBI_def {K : Type u} (φ : ModalFormula K) :
    toBiBBI φ = match φ with
      | .var k => .var k
      | .top => .top
      | .bot => .bot
      | .and ψ χ => (toBiBBI ψ).and (toBiBBI χ)
      | .or ψ χ => (toBiBBI ψ).or (toBiBBI χ)
      | .neg ψ => (toBiBBI ψ).neg
      | .box ψ => BiBBIFormula.magicWand .top (toBiBBI ψ)
      | .dia ψ => BiBBIFormula.septraction .top (toBiBBI ψ) := by
  cases φ <;> rfl

/-- `toBiBBI` on propositional variables. -/
@[simp] lemma toBiBBI_var {K : Type u} (k : K) : toBiBBI (ModalFormula.var k) = .var k := rfl

/-- `toBiBBI` on $\top$. -/
@[simp] lemma toBiBBI_top {K : Type u} : toBiBBI (.top : ModalFormula K) = .top := rfl

/-- `toBiBBI` on $\bot$. -/
@[simp] lemma toBiBBI_bot {K : Type u} : toBiBBI (.bot : ModalFormula K) = .bot := rfl

/-- `toBiBBI` on conjunction. -/
@[simp] lemma toBiBBI_and {K : Type u} (φ ψ : ModalFormula K) :
    toBiBBI (φ.and ψ) = (toBiBBI φ).and (toBiBBI ψ) := rfl

/-- `toBiBBI` on disjunction. -/
@[simp] lemma toBiBBI_or {K : Type u} (φ ψ : ModalFormula K) :
    toBiBBI (φ.or ψ) = (toBiBBI φ).or (toBiBBI ψ) := rfl

/-- `toBiBBI` on negation. -/
@[simp] lemma toBiBBI_neg {K : Type u} (φ : ModalFormula K) :
    toBiBBI φ.neg = (toBiBBI φ).neg := rfl

/-- `toBiBBI` on necessity $\Box$. -/
@[simp] lemma toBiBBI_box {K : Type u} (φ : ModalFormula K) :
    toBiBBI φ.box = BiBBIFormula.magicWand .top (toBiBBI φ) := rfl

/-- `toBiBBI` on possibility $\Diamond$. -/
@[simp] lemma toBiBBI_dia {K : Type u} (φ : ModalFormula K) :
    toBiBBI φ.dia = BiBBIFormula.septraction .top (toBiBBI φ) := rfl

/-- `toBiBBI` preserves classical implication. -/
@[simp] lemma toBiBBI_imp {K : Type u} (φ ψ : ModalFormula K) :
    toBiBBI (φ.imp ψ) = (toBiBBI φ).imp (toBiBBI ψ) := by
  simp [ModalFormula.imp_def, BiBBIFormula.imp_def]

/-- `toBiBBI` preserves biconditionals. -/
@[simp] lemma toBiBBI_modalIff {K : Type u} (φ ψ : ModalFormula K) :
    toBiBBI (modalIff φ ψ) = (toBiBBI φ).iff (toBiBBI ψ) := by
  simp [modalIff_def, BiBBIFormula.iff_def]

/-- `toBiBBI` factors through `toBBI` followed by the syntactic inclusion `BBIFormula.toBiBBI`. -/
theorem toBiBBI_eq_toBBI_toBiBBI {K : Type u} (φ : ModalFormula K) :
    toBiBBI φ = (toBBI φ).toBiBBI := by
  induction φ <;> simp [*]

/-- Extended reverse translation $[-]'$ from `BiBBIFormula K` into `ModalFormula K`, mapping
$\varphi \lor^* \psi \mapsto [\varphi]' \lor [\psi]'$,
$\varphi \backslash^* \psi \mapsto [\varphi]' \land \neg[\psi]'$, and $\bot^* \mapsto \bot$. -/
@[expose, nolint defsWithUnderscore]
def biBBIToModal {K : Type u} : BiBBIFormula K → ModalFormula K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (biBBIToModal φ).and (biBBIToModal ψ)
  | .or φ ψ => (biBBIToModal φ).or (biBBIToModal ψ)
  | .neg φ => (biBBIToModal φ).neg
  | .unitI => .top
  | .sepConj φ ψ => (biBBIToModal φ).and (biBBIToModal ψ)
  | .magicWand φ ψ => (biBBIToModal φ).imp ((biBBIToModal ψ).box.or (biBBIToModal ψ))
  | .sepDisj φ ψ => (biBBIToModal φ).or (biBBIToModal ψ)
  | .coImp φ ψ => (biBBIToModal φ).and (biBBIToModal ψ).neg
  | .unitBot => .bot

/-- Definitional expansion of `biBBIToModal`. -/
lemma biBBIToModal_def {K : Type u} (φ : BiBBIFormula K) :
    biBBIToModal φ = match φ with
      | .var k => .var k
      | .top => .top
      | .bot => .bot
      | .and ψ χ => (biBBIToModal ψ).and (biBBIToModal χ)
      | .or ψ χ => (biBBIToModal ψ).or (biBBIToModal χ)
      | .neg ψ => (biBBIToModal ψ).neg
      | .unitI => .top
      | .sepConj ψ χ => (biBBIToModal ψ).and (biBBIToModal χ)
      | .magicWand ψ χ => (biBBIToModal ψ).imp ((biBBIToModal χ).box.or (biBBIToModal χ))
      | .sepDisj ψ χ => (biBBIToModal ψ).or (biBBIToModal χ)
      | .coImp ψ χ => (biBBIToModal ψ).and (biBBIToModal χ).neg
      | .unitBot => .bot := by
  cases φ <;> rfl

/-- `biBBIToModal` on propositional variables. -/
@[simp] lemma biBBIToModal_var {K : Type u} (k : K) :
    biBBIToModal (BiBBIFormula.var k) = .var k := rfl

/-- `biBBIToModal` on $\top$. -/
@[simp] lemma biBBIToModal_top {K : Type u} :
    biBBIToModal (.top : BiBBIFormula K) = .top := rfl

/-- `biBBIToModal` on $\bot$. -/
@[simp] lemma biBBIToModal_bot {K : Type u} :
    biBBIToModal (.bot : BiBBIFormula K) = .bot := rfl

/-- `biBBIToModal` on conjunction. -/
@[simp] lemma biBBIToModal_and {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.and ψ) = (biBBIToModal φ).and (biBBIToModal ψ) := rfl

/-- `biBBIToModal` on disjunction. -/
@[simp] lemma biBBIToModal_or {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.or ψ) = (biBBIToModal φ).or (biBBIToModal ψ) := rfl

/-- `biBBIToModal` on negation. -/
@[simp] lemma biBBIToModal_neg {K : Type u} (φ : BiBBIFormula K) :
    biBBIToModal φ.neg = (biBBIToModal φ).neg := rfl

/-- `biBBIToModal` on multiplicative unit $I$. -/
@[simp] lemma biBBIToModal_unitI {K : Type u} :
    biBBIToModal (.unitI : BiBBIFormula K) = .top := rfl

/-- `biBBIToModal` on separating conjunction. -/
@[simp] lemma biBBIToModal_sepConj {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.sepConj ψ) = (biBBIToModal φ).and (biBBIToModal ψ) := rfl

/-- `biBBIToModal` on magic wand. -/
@[simp] lemma biBBIToModal_magicWand {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.magicWand ψ) =
      (biBBIToModal φ).imp ((biBBIToModal ψ).box.or (biBBIToModal ψ)) := rfl

/-- `biBBIToModal` on multiplicative disjunction $\lor^*$. -/
@[simp] lemma biBBIToModal_sepDisj {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.sepDisj ψ) = (biBBIToModal φ).or (biBBIToModal ψ) := rfl

/-- `biBBIToModal` on co-implication $\backslash^*$. -/
@[simp] lemma biBBIToModal_coImp {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.coImp ψ) = (biBBIToModal φ).and (biBBIToModal ψ).neg := rfl

/-- `biBBIToModal` on multiplicative falsum $\bot^*$. -/
@[simp] lemma biBBIToModal_unitBot {K : Type u} :
    biBBIToModal (.unitBot : BiBBIFormula K) = .bot := rfl

/-- `biBBIToModal` preserves classical implication. -/
@[simp] lemma biBBIToModal_imp {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.imp ψ) = (biBBIToModal φ).imp (biBBIToModal ψ) := by
  simp [BiBBIFormula.imp_def, ModalFormula.imp_def]

/-- `biBBIToModal` preserves biconditionals. -/
@[simp] lemma biBBIToModal_iff {K : Type u} (φ ψ : BiBBIFormula K) :
    biBBIToModal (φ.iff ψ) = modalIff (biBBIToModal φ) (biBBIToModal ψ) := by
  simp [BiBBIFormula.iff_def, modalIff_def]

/-- On embedded `BBIFormula`s, `biBBIToModal` agrees with `toModal`. -/
@[simp] theorem biBBIToModal_bbiToBiBBI {K : Type u} (φ : BBIFormula K) :
    biBBIToModal φ.toBiBBI = toModal φ := by
  induction φ <;> simp [*]

/-- On `toBiBBI φ`, `biBBIToModal` coincides identically with `toModal (toBBI φ)`. -/
theorem biBBIToModal_toBiBBI_eq {K : Type u} (φ : ModalFormula K) :
    biBBIToModal (toBiBBI φ) = toModal (toBBI φ) := by
  rw [toBiBBI_eq_toBBI_toBiBBI, biBBIToModal_bbiToBiBBI]

/-- Soundness of `toBiBBI` for arbitrary axiomatic extensions of S4: if `ModalDerives Ax φ`, then
`BiBBIExtDerives (toBiBBI '' Ax) (toBiBBI φ)`. -/
theorem toBiBBI_sound_ext {K : Type u} {Ax : Set (ModalFormula K)} {φ : ModalFormula K}
    (h : ModalDerives Ax φ) : BiBBIExtDerives (toBiBBI '' Ax) (toBiBBI φ) := by
  have hbbi : BiBBIExtDerives (BBIFormula.toBiBBI '' (toBBI '' Ax)) (toBBI φ).toBiBBI :=
    BBIFormula.toBiBBI_sound_ext (toBBI_sound_ext h)
  have himg : BBIFormula.toBiBBI '' (toBBI '' Ax) = toBiBBI '' Ax := by
    rw [← Set.image_comp]
    exact Set.image_congr fun ψ _ ↦ (toBiBBI_eq_toBBI_toBiBBI ψ).symm
  rwa [himg, ← toBiBBI_eq_toBBI_toBiBBI] at hbbi

/-- Soundness of `toBiBBI` for base S4: if `S4Derives φ`, then `BiBBIDerives (toBiBBI φ)`. -/
theorem toBiBBI_sound {K : Type u} {φ : ModalFormula K} (h : S4Derives φ) :
    BiBBIDerives (toBiBBI φ) := by
  have h' := toBiBBI_sound_ext h
  rwa [Set.image_empty] at h'

private lemma classicalAxiom_biBBIToModal {K : Type u} {φ : BiBBIFormula K}
    (h : ClassicalAxiom .top .bot .neg .and .or φ) :
    ClassicalAxiom .top .bot .neg .and .or (biBBIToModal φ) := by
  cases h with
  | k ψ χ => exact .k (biBBIToModal ψ) (biBBIToModal χ)
  | s ψ χ δ => exact .s (biBBIToModal ψ) (biBBIToModal χ) (biBBIToModal δ)
  | dne ψ => exact .dne (biBBIToModal ψ)
  | top_intro => exact .top_intro
  | bot_elim ψ => exact .bot_elim (biBBIToModal ψ)
  | and_intro ψ χ => exact .and_intro (biBBIToModal ψ) (biBBIToModal χ)
  | and_left ψ χ => exact .and_left (biBBIToModal ψ) (biBBIToModal χ)
  | and_right ψ χ => exact .and_right (biBBIToModal ψ) (biBBIToModal χ)
  | or_left ψ χ => exact .or_left (biBBIToModal ψ) (biBBIToModal χ)
  | or_right ψ χ => exact .or_right (biBBIToModal ψ) (biBBIToModal χ)
  | or_elim ψ χ δ => exact .or_elim (biBBIToModal ψ) (biBBIToModal χ) (biBBIToModal δ)
  | neg_imp ψ => exact .neg_imp (biBBIToModal ψ)
  | imp_neg ψ => exact .imp_neg (biBBIToModal ψ)

/-- Soundness of the extended reverse translation `biBBIToModal` for arbitrary axiomatic extensions
of `BiBBI.b`: if `BiBBIExtDerives Ax φ`, then
`ModalDerives (biBBIToModal '' Ax) (biBBIToModal φ)`. -/
theorem biBBIToModal_sound_ext {K : Type u} {Ax : Set (BiBBIFormula K)} {φ : BiBBIFormula K}
    (h : BiBBIExtDerives Ax φ) : ModalDerives (biBBIToModal '' Ax) (biBBIToModal φ) := by
  induction h with
  | cpc hc => exact .cpc (classicalAxiom_biBBIToModal hc)
  | ax_mem hm => exact .ax_mem (Set.mem_image_of_mem biBBIToModal hm)
  | b1 ψ =>
    simp only [biBBIToModal_imp, biBBIToModal_sepConj, biBBIToModal_unitI]
    exact ModalDerives.of_propTaut (fun _ ↦ by simp)
  | b2 ψ =>
    simp only [biBBIToModal_imp, biBBIToModal_sepConj, biBBIToModal_unitI]
    exact ModalDerives.of_propTaut (fun _ ↦ by simp)
  | b3 ψ χ =>
    simp only [biBBIToModal_imp, biBBIToModal_sepConj]
    exact ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and]
      cases (ModalDerives.toPropForm (biBBIToModal ψ)).eval v <;>
        cases (ModalDerives.toPropForm (biBBIToModal χ)).eval v <;> rfl)
  | b4 ψ χ δ =>
    simp only [biBBIToModal_imp, biBBIToModal_sepConj]
    exact ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and]
      cases (ModalDerives.toPropForm (biBBIToModal ψ)).eval v <;>
        cases (ModalDerives.toPropForm (biBBIToModal χ)).eval v <;>
        cases (ModalDerives.toPropForm (biBBIToModal δ)).eval v <;> rfl)
  | mp _ _ ih1 ih2 =>
    simp only [biBBIToModal_imp] at ih1
    exact .mp ih1 ih2
  | @wand1 α β γ _ ih =>
    simp only [biBBIToModal_imp, biBBIToModal_magicWand] at ih
    simp only [biBBIToModal_imp, biBBIToModal_sepConj]
    let A := biBBIToModal α
    let B := biBBIToModal β
    let C := biBBIToModal γ
    have step : ModalDerives (biBBIToModal '' Ax)
        ((A.imp (B.imp (C.box.or C))).imp ((C.box.imp C).imp ((A.and B).imp C))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_or,
          ModalDerives.eval_toPropForm_and]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C.box).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;> rfl)
    exact .mp (.mp step ih) (.axT C)
  | @wand2 α β γ _ ih =>
    simp only [biBBIToModal_imp, biBBIToModal_sepConj] at ih
    simp only [biBBIToModal_imp, biBBIToModal_magicWand]
    let A := biBBIToModal α
    let B := biBBIToModal β
    let C := biBBIToModal γ
    have step : ModalDerives (biBBIToModal '' Ax)
        (((A.and B).imp C).imp (A.imp (B.imp (C.box.or C)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
          ModalDerives.eval_toPropForm_or]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C.box).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;> rfl)
    exact .mp step ih
  | @sep_mono α β γ δ _ _ ih1 ih2 =>
    simp only [biBBIToModal_imp] at ih1 ih2
    simp only [biBBIToModal_imp, biBBIToModal_sepConj]
    let A := biBBIToModal α
    let B := biBBIToModal β
    let C := biBBIToModal γ
    let D := biBBIToModal δ
    have step : ModalDerives (biBBIToModal '' Ax)
        ((A.imp C).imp ((B.imp D).imp ((A.and B).imp (C.and D)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;>
          cases (ModalDerives.toPropForm D).eval v <;> rfl)
    exact .mp (.mp step ih1) ih2
  | @sepDisj_mono α β γ δ _ _ ih1 ih2 =>
    simp only [biBBIToModal_imp] at ih1 ih2
    simp only [biBBIToModal_imp, biBBIToModal_sepDisj]
    let A := biBBIToModal α
    let B := biBBIToModal β
    let C := biBBIToModal γ
    let D := biBBIToModal δ
    have step : ModalDerives (biBBIToModal '' Ax)
        ((A.imp C).imp ((B.imp D).imp ((A.or B).imp (C.or D)))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_or]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;>
          cases (ModalDerives.toPropForm D).eval v <;> rfl)
    exact .mp (.mp step ih1) ih2
  | @resid1 α β γ _ ih =>
    simp only [biBBIToModal_imp, biBBIToModal_sepDisj] at ih
    simp only [biBBIToModal_imp, biBBIToModal_coImp]
    let A := biBBIToModal α
    let B := biBBIToModal β
    let C := biBBIToModal γ
    have step : ModalDerives (biBBIToModal '' Ax)
        ((A.imp (B.or C)).imp ((A.and B.neg).imp C)) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_or,
          ModalDerives.eval_toPropForm_and, ModalDerives.eval_toPropForm_neg]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;> rfl)
    exact .mp step ih
  | @resid2 α β γ _ ih =>
    simp only [biBBIToModal_imp, biBBIToModal_coImp] at ih
    simp only [biBBIToModal_imp, biBBIToModal_sepDisj]
    let A := biBBIToModal α
    let B := biBBIToModal β
    let C := biBBIToModal γ
    have step : ModalDerives (biBBIToModal '' Ax)
        (((A.and B.neg).imp C).imp (A.imp (B.or C))) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
          ModalDerives.eval_toPropForm_neg, ModalDerives.eval_toPropForm_or]
        cases (ModalDerives.toPropForm A).eval v <;>
          cases (ModalDerives.toPropForm B).eval v <;>
          cases (ModalDerives.toPropForm C).eval v <;> rfl)
    exact .mp step ih
  | sepDisj_comm α β =>
    simp only [biBBIToModal_imp, biBBIToModal_sepDisj]
    exact ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_or]
      cases (ModalDerives.toPropForm (biBBIToModal α)).eval v <;>
        cases (ModalDerives.toPropForm (biBBIToModal β)).eval v <;> rfl)

/-- Soundness of `biBBIToModal` for base `BiBBI.b`: if `BiBBIDerives φ`, then
`S4Derives (biBBIToModal φ)`. -/
theorem biBBIToModal_sound {K : Type u} {φ : BiBBIFormula K} (h : BiBBIDerives φ) :
    S4Derives (biBBIToModal φ) := by
  have h' := biBBIToModal_sound_ext h
  rwa [Set.image_empty] at h'

/-- The `BiBBI` associativity axiom for $\lor^*$ translates under `biBBIToModal` to an S4
theorem. -/
theorem s4_biBBIToModal_sepDisj_assoc {K : Type u} (α β γ : BiBBIFormula K) :
    S4Derives (biBBIToModal (((α.sepDisj β).sepDisj γ).iff (α.sepDisj (β.sepDisj γ)))) := by
  simp only [biBBIToModal_iff, biBBIToModal_sepDisj]
  exact ModalDerives.of_propTaut (fun v ↦ by
    simp only [ModalDerives.eval_toPropForm_modalIff, ModalDerives.eval_toPropForm_or]
    cases (ModalDerives.toPropForm (biBBIToModal α)).eval v <;>
      cases (ModalDerives.toPropForm (biBBIToModal β)).eval v <;>
      cases (ModalDerives.toPropForm (biBBIToModal γ)).eval v <;> rfl)

/-- The `BiBBI` unit axiom $(\bot^* \lor^* \alpha) \leftrightarrow \alpha$ translates under
`biBBIToModal` to an S4 theorem. -/
theorem s4_biBBIToModal_unitBot_sepDisj {K : Type u} (α : BiBBIFormula K) :
    S4Derives (biBBIToModal ((BiBBIFormula.unitBot.sepDisj α).iff α)) := by
  simp only [biBBIToModal_iff, biBBIToModal_sepDisj, biBBIToModal_unitBot]
  exact ModalDerives.of_propTaut (fun v ↦ by
    simp only [ModalDerives.eval_toPropForm_modalIff, ModalDerives.eval_toPropForm_or,
      ModalDerives.eval_toPropForm_bot]
    cases (ModalDerives.toPropForm (biBBIToModal α)).eval v <;> rfl)

/-- The Classical BI (`CBI`) De Morgan unit axiom $\bot^* \leftrightarrow \neg I$ translates under
`biBBIToModal` to an S4 theorem. -/
theorem s4_biBBIToModal_cbi_unitBot (K : Type u) :
    S4Derives (biBBIToModal
      ((BiBBIFormula.unitBot : BiBBIFormula K).iff BiBBIFormula.unitI.neg)) := by
  simp only [biBBIToModal_iff, biBBIToModal_unitBot, biBBIToModal_neg, biBBIToModal_unitI]
  exact ModalDerives.of_propTaut (fun _ ↦ by simp)

/-- The Classical BI (`CBI`) De Morgan duality $(\alpha \lor^* \beta) \leftrightarrow
\neg(\neg\alpha * \neg\beta)$ translates under `biBBIToModal` to an S4 theorem. -/
theorem s4_biBBIToModal_cbi_sepDisj {K : Type u} (α β : BiBBIFormula K) :
    S4Derives (biBBIToModal ((α.sepDisj β).iff (α.neg.sepConj β.neg).neg)) := by
  simp only [biBBIToModal_iff, biBBIToModal_sepDisj, biBBIToModal_neg, biBBIToModal_sepConj]
  exact ModalDerives.of_propTaut (fun v ↦ by
    simp only [ModalDerives.eval_toPropForm_modalIff, ModalDerives.eval_toPropForm_or,
      ModalDerives.eval_toPropForm_neg, ModalDerives.eval_toPropForm_and]
    cases (ModalDerives.toPropForm (biBBIToModal α)).eval v <;>
      cases (ModalDerives.toPropForm (biBBIToModal β)).eval v <;> rfl)

/-- The Classical BI (`CBI`) De Morgan duality $(\alpha \backslash^* \beta) \leftrightarrow
\neg(\neg\beta \mathrel{-\mkern-6mu*} \neg\alpha)$ translates under `biBBIToModal` to an S4 theorem
using axiom `T`. -/
theorem s4_biBBIToModal_cbi_coImp {K : Type u} (α β : BiBBIFormula K) :
    S4Derives (biBBIToModal ((α.coImp β).iff (β.neg.magicWand α.neg).neg)) := by
  simp only [biBBIToModal_iff, biBBIToModal_coImp, biBBIToModal_neg, biBBIToModal_magicWand]
  let A := biBBIToModal α
  let B := biBBIToModal β
  have step : S4Derives
      ((A.neg.box.imp A.neg).imp
        (modalIff (A.and B.neg) (B.neg.imp (A.neg.box.or A.neg)).neg)) :=
    ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_modalIff,
        ModalDerives.eval_toPropForm_and, ModalDerives.eval_toPropForm_neg,
        ModalDerives.eval_toPropForm_or]
      cases (ModalDerives.toPropForm A).eval v <;>
        cases (ModalDerives.toPropForm A.neg.box).eval v <;>
        cases (ModalDerives.toPropForm B).eval v <;> rfl)
  exact .mp step (.axT A.neg)

end BiBBIHilbertAndTranslations

section CancellationFaithfulnessAndEmbeddingBiBBI

/-- Sharp modal-erasure characterization of `biBBIToModal ∘ toBiBBI`: for every modal formula
$\varphi$, `ModalDerives Ax (modalIff (stripModal φ) (biBBIToModal (toBiBBI φ)))`. -/
theorem biBBIToModal_toBiBBI_iff_stripModal {K : Type u} (Ax : Set (ModalFormula K))
    (φ : ModalFormula K) :
    ModalDerives Ax (modalIff (stripModal φ) (biBBIToModal (toBiBBI φ))) := by
  rw [biBBIToModal_toBiBBI_eq]
  exact toModal_toBBI_iff_stripModal Ax φ

/-- Base S4 specialization of `biBBIToModal_toBiBBI_iff_stripModal`. -/
theorem s4_biBBIToModal_toBiBBI_iff_stripModal {K : Type u} (φ : ModalFormula K) :
    S4Derives (modalIff (stripModal φ) (biBBIToModal (toBiBBI φ))) :=
  biBBIToModal_toBiBBI_iff_stripModal ∅ φ

/-- Counterexample refuting naive cancellation `S4Derives (modalIff φ (biBBIToModal (toBiBBI φ)))`
at `φ = (ModalFormula.var 0).box`. -/
theorem not_s4_biBBIToModal_toBiBBI_iff :
    ¬ S4Derives (modalIff (ModalFormula.var 0).box
      (biBBIToModal (toBiBBI (ModalFormula.var 0).box))) := by
  rw [biBBIToModal_toBiBBI_eq]
  exact not_s4_toModal_toBBI_iff

private lemma classicalAxiom_biBBI_validInModel {K : Type u} {M : Type w} (F : BiBBIFrame M)
    (v : K → Set M) {φ : BiBBIFormula K}
    (h : ClassicalAxiom .top .bot .neg .and .or φ) : φ.ValidInModel F v := by
  intro r
  cases h <;> simp only [BiBBIFormula.forces_or, BiBBIFormula.forces_neg,
    BiBBIFormula.forces_top, BiBBIFormula.forces_bot, BiBBIFormula.forces_and] <;> tauto

/-- Soundness of `BiBBIExtDerives Ax` with respect to relational `BiBBIFrame` models globally
validating `Ax`. -/
theorem biBBIExtDerives_validInModel {K : Type u} {M : Type w} {Ax : Set (BiBBIFormula K)}
    (F : BiBBIFrame M) (v : K → Set M) (hAx : ∀ γ ∈ Ax, γ.ValidInModel F v)
    {φ : BiBBIFormula K} (h : BiBBIExtDerives Ax φ) : φ.ValidInModel F v := by
  induction h with
  | cpc hc => exact classicalAxiom_biBBI_validInModel F v hc
  | ax_mem hm => exact hAx _ hm
  | b1 ψ =>
    intro r
    rw [BiBBIFormula.forces_imp]
    exact fun hψ ↦ ⟨F.e, r, (F.identity r r).mpr rfl, rfl, hψ⟩
  | b2 ψ =>
    intro r
    rw [BiBBIFormula.forces_imp]
    rintro ⟨r₁, r₂, hrel, rfl, hψ⟩
    rwa [← (F.identity r₂ r).mp hrel]
  | b3 ψ χ =>
    intro r
    rw [BiBBIFormula.forces_imp]
    rintro ⟨r₁, r₂, hrel, hψ, hχ⟩
    exact ⟨r₂, r₁, (F.commutativity r₁ r₂ r).mp hrel, hχ, hψ⟩
  | b4 ψ χ δ =>
    intro r
    rw [BiBBIFormula.forces_imp]
    rintro ⟨r₁, r', hrel1, hψ, ⟨r₂, r₃, hrel2, hχ, hδ⟩⟩
    obtain ⟨r'', h12, h123⟩ := F.associativity r₁ r₂ r₃ r ⟨r', hrel2, hrel1⟩
    exact ⟨r'', r₃, h123, ⟨r₁, r₂, h12, hψ, hχ⟩, hδ⟩
  | mp _ _ ih1 ih2 =>
    intro r
    exact (BiBBIFormula.forces_imp F v r _ _).mp (ih1 r) (ih2 r)
  | wand1 _ ih =>
    intro r
    rw [BiBBIFormula.forces_imp]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    exact (BiBBIFormula.forces_magicWand F v r₁ _ _).mp
      ((BiBBIFormula.forces_imp F v r₁ _ _).mp (ih r₁) hα) r₂ r hrel hβ
  | wand2 _ ih =>
    intro r
    rw [BiBBIFormula.forces_imp]
    intro hα r₁ r₂ hrel hβ
    exact (BiBBIFormula.forces_imp F v r₂ _ _).mp (ih r₂) ⟨r, r₁, hrel, hα, hβ⟩
  | sep_mono _ _ ih1 ih2 =>
    intro r
    rw [BiBBIFormula.forces_imp]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    exact ⟨r₁, r₂, hrel,
      (BiBBIFormula.forces_imp F v r₁ _ _).mp (ih1 r₁) hα,
      (BiBBIFormula.forces_imp F v r₂ _ _).mp (ih2 r₂) hβ⟩
  | sepDisj_mono _ _ ih1 ih2 =>
    intro r
    rw [BiBBIFormula.forces_imp]
    intro hdisj r₁ r₂ hco
    exact (hdisj r₁ r₂ hco).imp
      ((BiBBIFormula.forces_imp F v r₁ _ _).mp (ih1 r₁))
      ((BiBBIFormula.forces_imp F v r₂ _ _).mp (ih2 r₂))
  | resid1 _ ih =>
    intro r
    rw [BiBBIFormula.forces_imp]
    rintro ⟨r₁, r₂, hco, hα, hnβ⟩
    have hdisj := (BiBBIFormula.forces_imp F v r₁ _ _).mp (ih r₁) hα r₂ r hco
    exact hdisj.resolve_left hnβ
  | @resid2 α β γ _ ih =>
    intro r₁
    rw [BiBBIFormula.forces_imp]
    intro hα r₂ r₃ hco
    by_cases hβ : β.Forces F v r₂
    · exact Or.inl hβ
    · exact Or.inr ((BiBBIFormula.forces_imp F v r₃ _ _).mp (ih r₃) ⟨r₁, r₂, hco, hα, hβ⟩)
  | sepDisj_comm α β =>
    intro r
    rw [BiBBIFormula.forces_imp]
    intro hdisj r₁ r₂ hco
    exact (hdisj r₂ r₁ ((F.coCommutativity r₁ r₂ r).mp hco)).symm

/-- Semantic equivalence of `toBiBBI φ` in any `BiBBIFrame` model `(F, V)` and `φ` in the induced
S4 preorder model `(F.toResourceFrame.inducedS4Rel, V)`. -/
theorem forces_toBiBBI_iff {K : Type u} {M : Type w} (F : BiBBIFrame M) (V : K → Set M)
    (r : M) (φ : ModalFormula K) :
    (toBiBBI φ).Forces F V r ↔ φ.Satisfies F.toResourceFrame.inducedS4Rel V r := by
  rw [toBiBBI_eq_toBBI_toBiBBI, BBIFormula.forces_toBiBBI_iff F, forces_toBBI_iff]

private theorem toBiBBI_faithful_of_extra_valid {K : Type u} {Ax : Set (ModalFormula K)}
    {Extra : Set (BiBBIFormula K)}
    (hExtra : ∀ (W : Type u) (R : SetRel W W) [R.IsRefl] [R.IsTrans] (r₀ : W)
      (hroot : ∀ w : W, (r₀, w) ∈ R) (V : K → Set W) (γ : BiBBIFormula K),
      γ ∈ Extra → γ.ValidInModel (ResourceFrame.ofRootedPreorder R r₀ hroot).toBiBBIFrame V)
    {φ : ModalFormula K}
    (h : BiBBIExtDerives (Extra ∪ toBiBBI '' Ax) (toBiBBI φ)) :
    ModalDerives Ax φ := by
  by_contra hnot
  have hcon : ModalDerives.Consistent Ax (insert φ.neg ∅) := by
    apply ModalDerives.consistent_insert_neg_of_not_exists_conjList_imp
    rintro ⟨l, hl, hder⟩
    cases l with
    | nil => exact hnot (.mp hder (.cpc .top_intro))
    | cons γ _ => exact False.elim (hl γ List.mem_cons_self)
  obtain ⟨Δ₀, hsub, hΔ₀⟩ := ModalDerives.lindenbaum hcon
  let R := ModalDerives.canonicalRel Ax
  let V := ModalDerives.canonicalVal Ax
  let w₀ : ModalDerives.CanonicalWorld Ax := ⟨Δ₀, hΔ₀⟩
  let U : Set (ModalDerives.CanonicalWorld Ax) := {w | (w₀, w) ∈ R}
  have hU : R.IsUpwardClosed U := fun _ _ hw hvw ↦ R.trans hw hvw
  let R₀ := R.induce U
  have : R₀.IsRefl := ⟨fun u ↦ R.refl u.1⟩
  have : R₀.IsTrans := ⟨fun _ _ _ h1 h2 ↦ R.trans h1 h2⟩
  let r₀ : U := ⟨w₀, R.refl w₀⟩
  let V₀ := SetRel.restrictVal U V
  have hroot : ∀ w : U, (r₀, w) ∈ R₀ := fun w ↦ w.2
  let F : BiBBIFrame U := (ResourceFrame.ofRootedPreorder R₀ r₀ hroot).toBiBBIFrame
  have hAx_F : ∀ γ ∈ Extra ∪ toBiBBI '' Ax, γ.ValidInModel F V₀ := by
    rintro γ (hγE | ⟨α, hα, rfl⟩)
    · exact hExtra U R₀ r₀ hroot V₀ γ hγE
    · intro w
      rw [forces_toBiBBI_iff]
      dsimp only [F]
      rw [ResourceFrame.toBiBBIFrame_toResourceFrame, inducedS4Rel_ofRootedPreorder,
        hU.satisfies_induce_iff V w α, ModalDerives.truth_lemma]
      exact w.1.2.mem_of_derives (.ax_mem hα)
  have hφ_r₀ := biBBIExtDerives_validInModel F V₀ hAx_F h r₀
  rw [forces_toBiBBI_iff] at hφ_r₀
  dsimp only [F] at hφ_r₀
  rw [ResourceFrame.toBiBBIFrame_toResourceFrame, inducedS4Rel_ofRootedPreorder,
    hU.satisfies_induce_iff V r₀ φ, ModalDerives.truth_lemma] at hφ_r₀
  have hneg_r₀ : φ.neg ∈ Δ₀ := hsub (Set.mem_insert φ.neg ∅)
  exact ((hΔ₀.neg_mem_iff φ).mp hneg_r₀) hφ_r₀

/-- Faithfulness of `toBiBBI` for arbitrary axiomatic extensions of S4 into `BiBBI.b`: if
`BiBBIExtDerives (toBiBBI '' Ax) (toBiBBI φ)`, then `ModalDerives Ax φ`. -/
theorem toBiBBI_faithful_ext {K : Type u} {Ax : Set (ModalFormula K)} {φ : ModalFormula K}
    (h : BiBBIExtDerives (toBiBBI '' Ax) (toBiBBI φ)) : ModalDerives Ax φ := by
  refine toBiBBI_faithful_of_extra_valid (Extra := ∅)
    (fun _ _ _ _ _ _ _ _ hmem ↦ False.elim hmem) ?_
  rwa [Set.empty_union]

/-- Faithfulness of `toBiBBI` from base `BiBBI.b` to base S4: if `BiBBIDerives (toBiBBI φ)`, then
`S4Derives φ`. -/
theorem toBiBBI_faithful {K : Type u} {φ : ModalFormula K} (h : BiBBIDerives (toBiBBI φ)) :
    S4Derives φ := by
  apply toBiBBI_faithful_ext
  rwa [Set.image_empty]

/-- Parametric soundness and faithfulness equivalence of `toBiBBI` between `ModalDerives Ax` and
`BiBBIExtDerives (toBiBBI '' Ax)`. -/
theorem toBiBBI_iff_ext {K : Type u} {Ax : Set (ModalFormula K)} {φ : ModalFormula K} :
    ModalDerives Ax φ ↔ BiBBIExtDerives (toBiBBI '' Ax) (toBiBBI φ) :=
  ⟨toBiBBI_sound_ext, toBiBBI_faithful_ext⟩

/-- Soundness and faithfulness equivalence of `toBiBBI` between base S4 and base `BiBBI.b`. -/
theorem toBiBBI_iff {K : Type u} {φ : ModalFormula K} :
    S4Derives φ ↔ BiBBIDerives (toBiBBI φ) :=
  ⟨toBiBBI_sound, toBiBBI_faithful⟩

/-- Valid soundness direction of the `BiBBI` extra-axiom embedding under the strengthened
precondition `S4Derives (biBBIToModal β)`: if `ModalDerives (insert (biBBIToModal β) Ax) α`, then
`BiBBIExtDerives (insert β (toBiBBI '' Ax)) (toBiBBI α)`. -/
theorem toBiBBI_sound_insert_of_s4Derives {K : Type u} {Ax : Set (ModalFormula K)}
    {α : ModalFormula K} {β : BiBBIFormula K} (hβ : S4Derives (biBBIToModal β))
    (h : ModalDerives (insert (biBBIToModal β) Ax) α) :
    BiBBIExtDerives (insert β (toBiBBI '' Ax)) (toBiBBI α) := by
  have hAx : ModalDerives Ax α :=
    (ModalDerives.insert_iff_of_derives (ModalDerives.mono (Set.empty_subset Ax) hβ) α).mp h
  exact BiBBIExtDerives.mono (Set.subset_insert β _) (toBiBBI_sound_ext hAx)

/-- Full biconditional `ModalDerives (insert (biBBIToModal β) Ax) α ↔
BiBBIExtDerives (insert β (toBiBBI '' Ax)) (toBiBBI α)` whenever `S4Derives (biBBIToModal β)` and
`β` is frame-valid on `(ResourceFrame.ofRootedPreorder R r₀ hroot).toBiBBIFrame` for every rooted
preorder `(W, R, r₀)` in `Type u`. -/
theorem embedding_biBBI_iff_of_validOnRootedPreorder {K : Type u} {Ax : Set (ModalFormula K)}
    {α : ModalFormula K} {β : BiBBIFormula K} (hβ : S4Derives (biBBIToModal β))
    (hvalid : ∀ (W : Type u) (R : SetRel W W) [R.IsRefl] [R.IsTrans] (r₀ : W)
      (hroot : ∀ w : W, (r₀, w) ∈ R),
      β.ValidOnFrame (ResourceFrame.ofRootedPreorder R r₀ hroot).toBiBBIFrame) :
    ModalDerives (insert (biBBIToModal β) Ax) α ↔
      BiBBIExtDerives (insert β (toBiBBI '' Ax)) (toBiBBI α) := by
  refine ⟨toBiBBI_sound_insert_of_s4Derives hβ, fun h ↦ ?_⟩
  have hAx : ModalDerives Ax α := by
    refine toBiBBI_faithful_of_extra_valid (Extra := {β})
      (fun W R _ _ r₀ hroot V γ hγ ↦ ?_) ?_
    · rw [Set.mem_singleton_iff.mp hγ]
      exact hvalid W R r₀ hroot V
    · rwa [Set.singleton_union]
  exact ModalDerives.mono (Set.subset_insert _ _) hAx

/-- Concrete instantiation of `embedding_biBBI_iff_of_validOnRootedPreorder` on the
Brotherston–Villard $\lor^*$-associativity axiom. -/
theorem embedding_biBBI_iff_sepDisj_assoc {K : Type u} {Ax : Set (ModalFormula K)}
    (α : ModalFormula K) (φ ψ χ : BiBBIFormula K) :
    let β := ((φ.sepDisj ψ).sepDisj χ).iff (φ.sepDisj (ψ.sepDisj χ))
    ModalDerives (insert (biBBIToModal β) Ax) α ↔
      BiBBIExtDerives (insert β (toBiBBI '' Ax)) (toBiBBI α) :=
  embedding_biBBI_iff_of_validOnRootedPreorder (s4_biBBIToModal_sepDisj_assoc φ ψ χ)
    fun _ _ _ _ _ _ _ r ↦ by
      simp only [BiBBIFormula.forces_iff, BiBBIFormula.forces_toBiBBIFrame_sepDisj, or_assoc]

/-- Concrete instantiation of `embedding_biBBI_iff_of_validOnRootedPreorder` on the
Brotherston–Villard $\bot^*$-unit axiom $(\bot^* \lor^* \varphi) \leftrightarrow \varphi$. -/
theorem embedding_biBBI_iff_unitBot_sepDisj {K : Type u} {Ax : Set (ModalFormula K)}
    (α : ModalFormula K) (φ : BiBBIFormula K) :
    let β := (BiBBIFormula.unitBot.sepDisj φ).iff φ
    ModalDerives (insert (biBBIToModal β) Ax) α ↔
      BiBBIExtDerives (insert β (toBiBBI '' Ax)) (toBiBBI α) :=
  embedding_biBBI_iff_of_validOnRootedPreorder (s4_biBBIToModal_unitBot_sepDisj φ)
    fun _ _ _ _ _ _ V r ↦ by
      simp only [BiBBIFormula.forces_iff, BiBBIFormula.forces_toBiBBIFrame_sepDisj]
      exact ⟨fun h ↦ h.resolve_left (BiBBIFormula.forces_toBiBBIFrame_unitBot _ V r), Or.inr⟩

/-- Counterexample refuting the soundness direction of the extra-axiom biconditional under the
literal precondition `ModalDerives {α} (biBBIToModal β)`: taking `α = .bot` and
`β = (.var 0).sepConj (.var 0).neg` satisfies `ModalDerives {.bot} (biBBIToModal β)` and
`ModalDerives {biBBIToModal β} .bot`, while `¬ BiBBIExtDerives {β} (toBiBBI .bot)`. -/
theorem not_embedding_biBBI_of_modalDerives_singleton :
    let α : ModalFormula ℕ := .bot
    let β : BiBBIFormula ℕ := (BiBBIFormula.var 0).sepConj (BiBBIFormula.var 0).neg
    ModalDerives {α} (biBBIToModal β) ∧
      ModalDerives {biBBIToModal β} α ∧
      ¬ BiBBIExtDerives {β} (toBiBBI α) := by
  dsimp only
  let β : BiBBIFormula ℕ := (BiBBIFormula.var 0).sepConj (BiBBIFormula.var 0).neg
  refine ⟨.mp (.cpc (.bot_elim _)) (.ax_mem (Set.mem_singleton _)), ?_, ?_⟩
  · have hmem : ModalDerives {biBBIToModal β} ((ModalFormula.var 0).and (ModalFormula.var 0).neg) :=
      .ax_mem (Set.mem_singleton _)
    have step : ModalDerives {biBBIToModal β}
        (((ModalFormula.var 0).and (ModalFormula.var 0).neg).imp .bot) :=
      ModalDerives.of_propTaut (fun v ↦ by
        simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_and,
          ModalDerives.eval_toPropForm_neg, ModalDerives.eval_toPropForm_bot,
          ModalDerives.eval_toPropForm_var]
        cases v (.var 0) <;> rfl)
    exact .mp step hmem
  · intro hder
    let relOpt : Option Bool → Option Bool → Option Bool → Prop
      | none, b, c => b = c
      | some a, none, c => some a = c
      | some _, some _, _ => True
    let F₀ : ResourceFrame (Option Bool) := {
      e := none
      relSet := fun a b ↦ { c | relOpt a b c }
      identity_mem := fun _ _ ↦ Iff.rfl
      commutativity_mem := fun r₁ r₂ _ ↦ by cases r₁ <;> cases r₂ <;> rfl
      associativity_mem := by
        intro r₁ r₂ r₃ r₄ ⟨r', h23, h1⟩
        cases r₁ with
        | none => exact ⟨r₂, rfl, h1 ▸ h23⟩
        | some a =>
          cases r₂ with
          | none => exact ⟨some a, rfl, h23 ▸ h1⟩
          | some b =>
            cases r₃ with
            | none =>
              dsimp only [relOpt] at h23
              subst h23
              cases r₄ with
              | none => exact ⟨none, trivial, rfl⟩
              | some d => exact ⟨some d, trivial, rfl⟩
            | some c => exact ⟨some true, trivial, trivial⟩
    }
    let v : ℕ → Set (Option Bool) := fun _ ↦ {some true}
    have hβ_valid : ∀ γ ∈ ({β} : Set (BiBBIFormula ℕ)), γ.ValidInModel F₀.toBiBBIFrame v := by
      rintro γ rfl r
      exact ⟨some true, some false, trivial, rfl, by simp [v]⟩
    exact biBBIExtDerives_validInModel F₀.toBiBBIFrame v hβ_valid hder none

/-- Counterexample refuting the faithfulness direction of the extra-axiom biconditional even under
`S4Derives (biBBIToModal β)`: taking `α = p₀ → □p₀` and `β = p₀ → (⊤ -* p₀)` satisfies
`S4Derives (biBBIToModal β)` and `BiBBIExtDerives {β} (toBiBBI α)`, while
`¬ ModalDerives {biBBIToModal β} α`. -/
theorem not_embedding_biBBI_faithful_of_s4Derives :
    let α : ModalFormula ℕ := (ModalFormula.var 0).imp (ModalFormula.var 0).box
    let β : BiBBIFormula ℕ := (BiBBIFormula.var 0).imp (.magicWand .top (.var 0))
    S4Derives (biBBIToModal β) ∧
      BiBBIExtDerives {β} (toBiBBI α) ∧
      ¬ ModalDerives {biBBIToModal β} α := by
  dsimp only
  let α : ModalFormula ℕ := (ModalFormula.var 0).imp (ModalFormula.var 0).box
  let β : BiBBIFormula ℕ := (BiBBIFormula.var 0).imp (.magicWand .top (.var 0))
  have hβ : S4Derives (biBBIToModal β) := by
    simp only [β, biBBIToModal_imp, biBBIToModal_var, biBBIToModal_magicWand, biBBIToModal_top]
    exact ModalDerives.of_propTaut (fun v ↦ by
      simp only [ModalDerives.eval_toPropForm_imp, ModalDerives.eval_toPropForm_top,
        ModalDerives.eval_toPropForm_or, ModalDerives.eval_toPropForm_box,
        ModalDerives.eval_toPropForm_var]
      cases v (.var 0) <;> cases v (ModalFormula.var 0).box <;> rfl)
  refine ⟨hβ, .ax_mem (Set.mem_singleton β), ?_⟩
  intro hmod
  let R : SetRel Bool Bool := Set.univ
  have : R.IsRefl := ⟨fun _ ↦ Set.mem_univ _⟩
  have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  let V : ℕ → Set Bool := fun _ ↦ {false}
  have hAx : ∀ ψ ∈ ({biBBIToModal β} : Set (ModalFormula ℕ)), ψ.ValidInModel R V := by
    rintro ψ rfl
    exact S4Derives.validInModel R V hβ
  have hval := ModalDerives.validInModel hAx hmod false
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_var,
    ModalFormula.satisfies_box] at hval
  exact Bool.noConfusion (hval rfl true (Set.mem_univ _))

end CancellationFaithfulnessAndEmbeddingBiBBI

end Papers.arxiv_2608_07203
