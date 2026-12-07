module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, Daniel Kirchner,
   "First-Order Modal Logic in HOL: Deep and Shallow Embeddings with Automated Faithfulness
   (Extended Preprint)", arXiv:2607.10880 (v2), https://arxiv.org/abs/2607.10880. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Function.Basic

/-!
# Maximal and Minimal Shallow Embeddings of First-Order Modal Logic

Formalizes the maximal (heavyweight) and minimal (locale-style lightweight) shallow embeddings
of first-order modal logic (FML) with constant-domain Kripke semantics in HOL (`arXiv:2607.10880v2`,
§§5–6).

## Main declarations

- `Papers.«arxiv-2607.10880».MaxShallow`: maximal shallow formula type abstracting over world
  universe, accessibility relation, interpretation, individual domain, assignment, and world.
- `Papers.«arxiv-2607.10880».atmS`, `negS`, `andS`, `exS`, `diaS`, `orS`, `impS`, `allS`, `boxS`,
  `relTruthS`, `valS`: maximal shallow connectives, relative truth, and validity.
- `Papers.«arxiv-2607.10880».MinS`: minimal shallow embedding parameterized by world set `WW`,
  accessibility relation `RR`, interpretation `II`, and variable assignment `gg`, with primitives
  `atmM`, `negM`, `andM`, `exM`, `diaM`, derived connectives `orM`, `impM`, `allM`, `boxM`,
  relative truth `relTruthM`, and validity `valM`.

## Source correspondence

- `MinFMLinHOL_shallow.thy` (Figure `fig:MinFMLinHOL_shallow`): `MaxShallow`, `atmS`, `negS`,
  `andS`, `exS`, `diaS`, `orS`, `impS`, `allS`, `boxS`, `relTruthS`, `valS`.
- `MinFMLinHOL_shallow_minimal_locale.thy` (Figure `fig:MinFMLinHOL_shallow_minimal_locale`):
  `MinS.atmM`, `MinS.negM`, `MinS.andM`, `MinS.exM`, `MinS.diaM`, `MinS.orM`, `MinS.impM`,
  `MinS.allM`, `MinS.boxM`, `MinS.relTruthM`, `MinS.valM`.
- `MinFMLinHOL_shallow_minimal.thy` (Figure `fig:MinFMLinHOL_shallow_minimal`): parameter-level
  instantiation of `MinS` over arbitrary fixed `(RR, II, gg, WW)`.
-/

public section

namespace Papers.arxiv_2607_10880

universe u v r

section MaximalShallow

/-- Maximal shallow formula type over signature type `Sig`, world type `w`, and individual domain
type `D`, abstracting explicitly over world universe, accessibility relation, interpretation,
individual domain predicate, variable assignment, and evaluation world. -/
abbrev MaxShallow (Sig : Type r) (w : Type u) (D : Type v) : Type (max r u v) :=
  Set w → SetRel w w → (Sig → w → SetRel D D) → Set D → (ℕ → D) → w → Prop

/-- Maximal shallow relational atom $r^s(x, y)$. -/
def atmS {Sig : Type r} {w : Type u} {D : Type v} (rel : Sig) (x y : ℕ) : MaxShallow Sig w D :=
  fun _ _ I _ g u ↦ (g x, g y) ∈ I rel u

/-- Definitional expansion of `atmS`. -/
lemma atmS_def {Sig : Type r} {w : Type u} {D : Type v} (rel : Sig) (x y : ℕ) :
    (atmS rel x y : MaxShallow Sig w D) = fun _ _ I _ g u ↦ (g x, g y) ∈ I rel u := by
  unfold atmS
  rfl

/-- Evaluation of `atmS`. -/
@[simp]
theorem atmS_apply {Sig : Type r} {w : Type u} {D : Type v} (rel : Sig) (x y : ℕ) (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    atmS rel x y W R I D₀ g u ↔ (g x, g y) ∈ I rel u := Iff.rfl

/-- Maximal shallow negation $\neg^s \varphi$. -/
def negS {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  fun W R I D₀ g u ↦ ¬ φ W R I D₀ g u

/-- Definitional expansion of `negS`. -/
lemma negS_def {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D) :
    negS φ = fun W R I D₀ g u ↦ ¬ φ W R I D₀ g u := by
  unfold negS
  rfl

/-- Evaluation of `negS`. -/
@[simp]
theorem negS_apply {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    negS φ W R I D₀ g u ↔ ¬ φ W R I D₀ g u := Iff.rfl

/-- Maximal shallow conjunction $\varphi \land^s \psi$. -/
def andS {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  fun W R I D₀ g u ↦ φ W R I D₀ g u ∧ ψ W R I D₀ g u

/-- Definitional expansion of `andS`. -/
lemma andS_def {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D) :
    andS φ ψ = fun W R I D₀ g u ↦ φ W R I D₀ g u ∧ ψ W R I D₀ g u := by
  unfold andS
  rfl

/-- Evaluation of `andS`. -/
@[simp]
theorem andS_apply {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    andS φ ψ W R I D₀ g u ↔ φ W R I D₀ g u ∧ ψ W R I D₀ g u := Iff.rfl

/-- Maximal shallow existential quantifier $\exists^s x.\, \varphi$. -/
def exS {Sig : Type r} {w : Type u} {D : Type v} (x : ℕ) (φ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  fun W R I D₀ g u ↦ ∃ d ∈ D₀, φ W R I D₀ (Function.update g x d) u

/-- Definitional expansion of `exS`. -/
lemma exS_def {Sig : Type r} {w : Type u} {D : Type v} (x : ℕ) (φ : MaxShallow Sig w D) :
    exS x φ = fun W R I D₀ g u ↦ ∃ d ∈ D₀, φ W R I D₀ (Function.update g x d) u := by
  unfold exS
  rfl

/-- Evaluation of `exS`. -/
@[simp]
theorem exS_apply {Sig : Type r} {w : Type u} {D : Type v} (x : ℕ) (φ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    exS x φ W R I D₀ g u ↔ ∃ d ∈ D₀, φ W R I D₀ (Function.update g x d) u := Iff.rfl

/-- Maximal shallow possibility $\Diamond^s \varphi$. -/
def diaS {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  fun W R I D₀ g u ↦ ∃ v ∈ W, (u, v) ∈ R ∧ φ W R I D₀ g v

/-- Definitional expansion of `diaS`. -/
lemma diaS_def {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D) :
    diaS φ = fun W R I D₀ g u ↦ ∃ v ∈ W, (u, v) ∈ R ∧ φ W R I D₀ g v := by
  unfold diaS
  rfl

/-- Evaluation of `diaS`. -/
@[simp]
theorem diaS_apply {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    diaS φ W R I D₀ g u ↔ ∃ v ∈ W, (u, v) ∈ R ∧ φ W R I D₀ g v := Iff.rfl

/-- Maximal shallow disjunction $\varphi \lor^s \psi$. -/
def orS {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  negS (andS (negS φ) (negS ψ))

/-- Definitional expansion of `orS`. -/
lemma orS_def {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D) :
    orS φ ψ = negS (andS (negS φ) (negS ψ)) := by
  unfold orS
  rfl

/-- Evaluation of `orS`. -/
@[simp]
theorem orS_apply {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    orS φ ψ W R I D₀ g u ↔ φ W R I D₀ g u ∨ ψ W R I D₀ g u := by
  simp only [orS_def, negS_apply, andS_apply]
  tauto

/-- Maximal shallow implication $\varphi \supset^s \psi$. -/
def impS {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  orS (negS φ) ψ

/-- Definitional expansion of `impS`. -/
lemma impS_def {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D) :
    impS φ ψ = orS (negS φ) ψ := by
  unfold impS
  rfl

/-- Evaluation of `impS`. -/
@[simp]
theorem impS_apply {Sig : Type r} {w : Type u} {D : Type v} (φ ψ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    impS φ ψ W R I D₀ g u ↔ (φ W R I D₀ g u → ψ W R I D₀ g u) := by
  simp only [impS_def, orS_apply, negS_apply]
  tauto

/-- Maximal shallow universal quantifier $\forall^s x.\, \varphi$. -/
def allS {Sig : Type r} {w : Type u} {D : Type v} (x : ℕ) (φ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  negS (exS x (negS φ))

/-- Definitional expansion of `allS`. -/
lemma allS_def {Sig : Type r} {w : Type u} {D : Type v} (x : ℕ) (φ : MaxShallow Sig w D) :
    allS x φ = negS (exS x (negS φ)) := by
  unfold allS
  rfl

/-- Evaluation of `allS`. -/
@[simp]
theorem allS_apply {Sig : Type r} {w : Type u} {D : Type v} (x : ℕ) (φ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    allS x φ W R I D₀ g u ↔ ∀ d ∈ D₀, φ W R I D₀ (Function.update g x d) u := by
  simp [allS_def]

/-- Maximal shallow necessity $\Box^s \varphi$. -/
def boxS {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D) :
    MaxShallow Sig w D :=
  negS (diaS (negS φ))

/-- Definitional expansion of `boxS`. -/
lemma boxS_def {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D) :
    boxS φ = negS (diaS (negS φ)) := by
  unfold boxS
  rfl

/-- Evaluation of `boxS`. -/
@[simp]
theorem boxS_apply {Sig : Type r} {w : Type u} {D : Type v} (φ : MaxShallow Sig w D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    boxS φ W R I D₀ g u ↔ ∀ v ∈ W, (u, v) ∈ R → φ W R I D₀ g v := by
  simp only [boxS_def, negS_apply, diaS_apply]
  push Not
  rfl

/-- Maximal shallow relative truth $\langle W, R, I, D_0 \rangle, g, u \models^s \varphi$. -/
def relTruthS {Sig : Type r} {w : Type u} {D : Type v} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ : MaxShallow Sig w D) :
    Prop :=
  φ W R I D₀ g u

/-- Definitional expansion of `relTruthS`. -/
lemma relTruthS_def {Sig : Type r} {w : Type u} {D : Type v} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ : MaxShallow Sig w D) :
    relTruthS W R I D₀ g u φ = φ W R I D₀ g u := by
  unfold relTruthS
  rfl

/-- Characterization of `relTruthS`. -/
@[simp]
theorem relTruthS_iff {Sig : Type r} {w : Type u} {D : Type v} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ : MaxShallow Sig w D) :
    relTruthS W R I D₀ g u φ ↔ φ W R I D₀ g u := Iff.rfl

/-- Maximal shallow validity $\models^s \varphi$ over types `w` and `D`. -/
def valS {Sig : Type r} (w : Type u) (D : Type v) (φ : MaxShallow Sig w D) : Prop :=
  ∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
    (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, relTruthS W R I D₀ g u φ

/-- Definitional expansion of `valS`. -/
lemma valS_def {Sig : Type r} (w : Type u) (D : Type v) (φ : MaxShallow Sig w D) :
    valS w D φ =
      (∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
        (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, relTruthS W R I D₀ g u φ) := by
  unfold valS
  rfl

/-- Characterization of `valS`. -/
@[simp]
theorem valS_iff {Sig : Type r} {w : Type u} {D : Type v} {φ : MaxShallow Sig w D} :
    valS w D φ ↔
      ∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
        (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, relTruthS W R I D₀ g u φ := Iff.rfl

end MaximalShallow

namespace MinS

section MinimalShallow

/-- Minimal shallow relational atom $r^m(x, y)$ relative to interpretation `II` and assignment `gg`.
-/
def atmM {Sig : Type r} {w : Type u} {D : Type v} (II : Sig → w → SetRel D D) (gg : ℕ → D)
    (rel : Sig) (x y : ℕ) : w → Prop :=
  fun u ↦ (gg x, gg y) ∈ II rel u

/-- Definitional expansion of `MinS.atmM`. -/
lemma atmM_def {Sig : Type r} {w : Type u} {D : Type v} (II : Sig → w → SetRel D D) (gg : ℕ → D)
    (rel : Sig) (x y : ℕ) :
    atmM II gg rel x y = fun u ↦ (gg x, gg y) ∈ II rel u := by
  unfold atmM
  rfl

/-- Evaluation of `MinS.atmM`. -/
@[simp]
theorem atmM_apply {Sig : Type r} {w : Type u} {D : Type v} (II : Sig → w → SetRel D D)
    (gg : ℕ → D) (rel : Sig) (x y : ℕ) (u : w) :
    atmM II gg rel x y u ↔ (gg x, gg y) ∈ II rel u := Iff.rfl

/-- Minimal shallow negation $\neg^m \varphi$. -/
def negM {w : Type u} (φ : w → Prop) : w → Prop := fun u ↦ ¬ φ u

/-- Definitional expansion of `MinS.negM`. -/
lemma negM_def {w : Type u} (φ : w → Prop) : negM φ = fun u ↦ ¬ φ u := by
  unfold negM
  rfl

/-- Evaluation of `MinS.negM`. -/
@[simp]
theorem negM_apply {w : Type u} (φ : w → Prop) (u : w) : negM φ u ↔ ¬ φ u := Iff.rfl

/-- Minimal shallow conjunction $\varphi \land^m \psi$. -/
def andM {w : Type u} (φ ψ : w → Prop) : w → Prop := fun u ↦ φ u ∧ ψ u

/-- Definitional expansion of `MinS.andM`. -/
lemma andM_def {w : Type u} (φ ψ : w → Prop) : andM φ ψ = fun u ↦ φ u ∧ ψ u := by
  unfold andM
  rfl

/-- Evaluation of `MinS.andM`. -/
@[simp]
theorem andM_apply {w : Type u} (φ ψ : w → Prop) (u : w) :
    andM φ ψ u ↔ φ u ∧ ψ u := Iff.rfl

/-- Minimal shallow existential quantifier $\exists^m d.\, \Phi(d)$ bound directly in HOL over
`ℕ`. -/
def exM {w : Type u} (Φ : ℕ → (w → Prop)) : w → Prop := fun u ↦ ∃ d : ℕ, Φ d u

/-- Definitional expansion of `MinS.exM`. -/
lemma exM_def {w : Type u} (Φ : ℕ → (w → Prop)) : exM Φ = fun u ↦ ∃ d : ℕ, Φ d u := by
  unfold exM
  rfl

/-- Evaluation of `MinS.exM`. -/
@[simp]
theorem exM_apply {w : Type u} (Φ : ℕ → (w → Prop)) (u : w) :
    exM Φ u ↔ ∃ d : ℕ, Φ d u := Iff.rfl

/-- Minimal shallow possibility $\Diamond^m \varphi$ restricted to world universe `WW` and
accessibility `RR`. -/
def diaM {w : Type u} (RR : SetRel w w) (WW : Set w) (φ : w → Prop) : w → Prop :=
  fun u ↦ ∃ v ∈ WW, (u, v) ∈ RR ∧ φ v

/-- Definitional expansion of `MinS.diaM`. -/
lemma diaM_def {w : Type u} (RR : SetRel w w) (WW : Set w) (φ : w → Prop) :
    diaM RR WW φ = fun u ↦ ∃ v ∈ WW, (u, v) ∈ RR ∧ φ v := by
  unfold diaM
  rfl

/-- Evaluation of `MinS.diaM`. -/
@[simp]
theorem diaM_apply {w : Type u} (RR : SetRel w w) (WW : Set w) (φ : w → Prop) (u : w) :
    diaM RR WW φ u ↔ ∃ v ∈ WW, (u, v) ∈ RR ∧ φ v := Iff.rfl

/-- Minimal shallow disjunction $\varphi \lor^m \psi$. -/
def orM {w : Type u} (φ ψ : w → Prop) : w → Prop := negM (andM (negM φ) (negM ψ))

/-- Definitional expansion of `MinS.orM`. -/
lemma orM_def {w : Type u} (φ ψ : w → Prop) : orM φ ψ = negM (andM (negM φ) (negM ψ)) := by
  unfold orM
  rfl

/-- Evaluation of `MinS.orM`. -/
@[simp]
theorem orM_apply {w : Type u} (φ ψ : w → Prop) (u : w) : orM φ ψ u ↔ φ u ∨ ψ u := by
  simp only [orM_def, negM_apply, andM_apply]
  tauto

/-- Minimal shallow implication $\varphi \supset^m \psi$. -/
def impM {w : Type u} (φ ψ : w → Prop) : w → Prop := orM (negM φ) ψ

/-- Definitional expansion of `MinS.impM`. -/
lemma impM_def {w : Type u} (φ ψ : w → Prop) : impM φ ψ = orM (negM φ) ψ := by
  unfold impM
  rfl

/-- Evaluation of `MinS.impM`. -/
@[simp]
theorem impM_apply {w : Type u} (φ ψ : w → Prop) (u : w) :
    impM φ ψ u ↔ (φ u → ψ u) := by
  simp only [impM_def, orM_apply, negM_apply]
  tauto

/-- Minimal shallow universal quantifier $\forall^m d.\, \Phi(d)$. -/
def allM {w : Type u} (Φ : ℕ → (w → Prop)) : w → Prop := fun u ↦ ∀ d : ℕ, Φ d u

/-- Definitional expansion of `MinS.allM`. -/
lemma allM_def {w : Type u} (Φ : ℕ → (w → Prop)) :
    allM Φ = fun u ↦ ∀ d : ℕ, Φ d u := by
  unfold allM
  rfl

/-- Evaluation of `MinS.allM`. -/
@[simp]
theorem allM_apply {w : Type u} (Φ : ℕ → (w → Prop)) (u : w) :
    allM Φ u ↔ ∀ d : ℕ, Φ d u := Iff.rfl

/-- Duality between `MinS.allM` and `MinS.exM`. -/
lemma allM_eq_negM_exM {w : Type u} (Φ : ℕ → (w → Prop)) :
    allM Φ = negM (exM (fun d ↦ negM (Φ d))) := by
  ext u
  simp

/-- Minimal shallow necessity $\Box^m \varphi$. -/
def boxM {w : Type u} (RR : SetRel w w) (WW : Set w) (φ : w → Prop) : w → Prop :=
  negM (diaM RR WW (negM φ))

/-- Definitional expansion of `MinS.boxM`. -/
lemma boxM_def {w : Type u} (RR : SetRel w w) (WW : Set w) (φ : w → Prop) :
    boxM RR WW φ = negM (diaM RR WW (negM φ)) := by
  unfold boxM
  rfl

/-- Evaluation of `MinS.boxM`. -/
@[simp]
theorem boxM_apply {w : Type u} (RR : SetRel w w) (WW : Set w) (φ : w → Prop) (u : w) :
    boxM RR WW φ u ↔ ∀ v ∈ WW, (u, v) ∈ RR → φ v := by
  simp only [boxM_def, negM_apply, diaM_apply]
  push Not
  rfl

/-- Minimal shallow relative truth $u \models^m \varphi$. -/
def relTruthM {w : Type u} (u : w) (φ : w → Prop) : Prop := φ u

/-- Definitional expansion of `MinS.relTruthM`. -/
lemma relTruthM_def {w : Type u} (u : w) (φ : w → Prop) : relTruthM u φ = φ u := by
  unfold relTruthM
  rfl

/-- Characterization of `MinS.relTruthM`. -/
@[simp]
theorem relTruthM_iff {w : Type u} (u : w) (φ : w → Prop) : relTruthM u φ ↔ φ u := Iff.rfl

/-- Minimal shallow validity $\models^m \varphi$ across all worlds in `WW`. -/
def valM {w : Type u} (WW : Set w) (φ : w → Prop) : Prop := ∀ u ∈ WW, relTruthM u φ

/-- Definitional expansion of `MinS.valM`. -/
lemma valM_def {w : Type u} (WW : Set w) (φ : w → Prop) :
    valM WW φ = ∀ u ∈ WW, relTruthM u φ := by
  unfold valM
  rfl

/-- Characterization of `MinS.valM`. -/
@[simp]
theorem valM_iff {w : Type u} (WW : Set w) (φ : w → Prop) :
    valM WW φ ↔ ∀ u ∈ WW, relTruthM u φ := Iff.rfl

end MinimalShallow

end MinS

end Papers.arxiv_2607_10880
