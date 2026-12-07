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

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Rel
public import Mathlib.Logic.Function.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Deep Embedding of First-Order Modal Logic in HOL

Formalizes the deep embedding of minimal first-order modal logic (FML) with binary relation atoms
over an abstract relation-symbol signature `R`, propositional connectives, existential
quantification, and normal possibility under constant-domain rigid-designator Kripke semantics
(`arXiv:2607.10880v2`, §§3–4).

## Main declarations

- `Papers.«arxiv-2607.10880».Formula`: inductive syntax of deep FML formulas with primitive binary
  relation atoms over `R`, negation, conjunction, existential quantification, and modal diamond.
- `Papers.«arxiv-2607.10880».Formula.or`, `imp`, `all`, `box`: derived deep connectives.
- `Papers.«arxiv-2607.10880».Formula.size`, `modalDepth`: structural size and modal nesting depth.
- `Papers.«arxiv-2607.10880».Formula.RelativeTruthD`: constant-domain relative truth predicate.
- `Papers.«arxiv-2607.10880».Formula.ValD`, `ValD'`: general and universal-domain validity,
  with `valD_imp_valD'`, `valD_iff_nonemptyW`, and `valD_iff_nonemptyD`.
- `Papers.«arxiv-2607.10880».ImpBotFormula`: implicational-falsum Boolean base and pointwise
  interderivability (`relativeTruthD_toImpBot_iff`, `relativeTruthIB_ofImpBot_iff`).
- `Papers.«arxiv-2607.10880».Formula.instCountable`: countability of deep FML formulas.

## Source correspondence

- `MinFMLinHOL_deep.thy` (Figure `fig:MinFMLinHOL_deep`): `Formula`, `or`, `imp`, `all`, `box`,
  `RelativeTruthD`, `ValD`, `ValD'`, `valD_imp_valD'` (`Val`), `valD_iff_nonemptyW`
  (`ValD_nonemptyW`).
- `MinFMLinHOL_deep_subst_lemma.thy` (lines 62–67): `Formula.modalDepth`.
- `MinFMLinHOL_ElementarySubstructure.thy` (line 25): `Formula.instCountable`.
- `MinFMLinHOL_paper_with_appendix.tex` (§3): `ImpBotFormula`, `Formula.toImpBot`,
  `ImpBotFormula.toFormula`, `relativeTruthD_toImpBot_iff`, `relativeTruthIB_ofImpBot_iff`.
-/

public section

namespace Papers.arxiv_2607_10880

universe u v r

/-- Inductive syntax of deep first-order modal logic formulas with binary relation atoms
`r(x, y)`, negation, conjunction, existential quantification, and modal diamond over an abstract
relation-symbol signature `R` and `ℕ`-indexed variables. -/
inductive Formula (R : Type r) : Type r
  | atm (r : R) (x y : ℕ) : Formula R
  | neg (φ : Formula R) : Formula R
  | and (φ ψ : Formula R) : Formula R
  | ex (x : ℕ) (φ : Formula R) : Formula R
  | dia (φ : Formula R) : Formula R
  deriving DecidableEq, Repr

namespace Formula

/-- Default formula `atm default 0 0`. -/
instance instInhabited {R : Type r} [Inhabited R] : Inhabited (Formula R) := ⟨.atm default 0 0⟩

/-- Nonemptiness of `Formula R` when the relation-symbol signature `R` is nonempty. -/
instance instNonempty {R : Type r} [Nonempty R] : Nonempty (Formula R) :=
  ⟨.atm (Classical.arbitrary R) 0 0⟩

/-- Derived disjunction $\varphi \lor^d \psi := \neg^d(\neg^d\varphi \land^d \neg^d\psi)$. -/
def or {R : Type r} (φ ψ : Formula R) : Formula R := (φ.neg.and ψ.neg).neg

/-- Definitional expansion of `Formula.or`. -/
lemma or_def {R : Type r} (φ ψ : Formula R) : φ.or ψ = (φ.neg.and ψ.neg).neg := by
  unfold or
  rfl

/-- Derived implication $\varphi \supset^d \psi := \neg^d\varphi \lor^d \psi$. -/
def imp {R : Type r} (φ ψ : Formula R) : Formula R := φ.neg.or ψ

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def {R : Type r} (φ ψ : Formula R) : φ.imp ψ = φ.neg.or ψ := by
  unfold imp
  rfl

/-- Derived universal quantifier $\forall^d x.\, \varphi := \neg^d(\exists^d x.\, \neg^d\varphi)$.
-/
def all {R : Type r} (x : ℕ) (φ : Formula R) : Formula R := (φ.neg.ex x).neg

/-- Definitional expansion of `Formula.all`. -/
lemma all_def {R : Type r} (x : ℕ) (φ : Formula R) : φ.all x = (φ.neg.ex x).neg := by
  unfold all
  rfl

/-- Derived necessity operator $\Box^d \varphi := \neg^d(\Diamond^d(\neg^d\varphi))$. -/
def box {R : Type r} (φ : Formula R) : Formula R := φ.neg.dia.neg

/-- Definitional expansion of `Formula.box`. -/
lemma box_def {R : Type r} (φ : Formula R) : φ.box = φ.neg.dia.neg := by
  unfold box
  rfl

/-- Structural size of a deep FML formula, strictly decreasing on immediate subformulas. -/
def size {R : Type r} : Formula R → ℕ
  | .atm _ _ _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .ex _ φ => φ.size + 1
  | .dia φ => φ.size + 1

/-- Definitional expansion of `Formula.size` on atoms. -/
@[simp] theorem size_atm {R : Type r} (r : R) (x y : ℕ) : (atm r x y).size = 1 := by
  conv_lhs => unfold size

/-- Definitional expansion of `Formula.size` on negations. -/
@[simp] theorem size_neg {R : Type r} (φ : Formula R) : φ.neg.size = φ.size + 1 := by
  conv_lhs => unfold size

/-- Definitional expansion of `Formula.size` on conjunctions. -/
@[simp] theorem size_and {R : Type r} (φ ψ : Formula R) :
    (φ.and ψ).size = φ.size + ψ.size + 1 := by
  conv_lhs => unfold size

/-- Definitional expansion of `Formula.size` on existentials. -/
@[simp] theorem size_ex {R : Type r} (x : ℕ) (φ : Formula R) : (φ.ex x).size = φ.size + 1 := by
  conv_lhs => unfold size

/-- Definitional expansion of `Formula.size` on diamonds. -/
@[simp] theorem size_dia {R : Type r} (φ : Formula R) : φ.dia.size = φ.size + 1 := by
  conv_lhs => unfold size

/-- Every formula has strictly positive structural size. -/
theorem size_pos {R : Type r} (φ : Formula R) : 0 < φ.size := by
  cases φ <;> simp

/-- Modal nesting depth of a deep FML formula. -/
def modalDepth {R : Type r} : Formula R → ℕ
  | .atm _ _ _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .ex _ φ => φ.modalDepth
  | .dia φ => φ.modalDepth + 1

/-- Modal depth of an atomic formula is `0`. -/
@[simp] theorem modalDepth_atm {R : Type r} (r : R) (x y : ℕ) : (atm r x y).modalDepth = 0 := by
  conv_lhs => unfold modalDepth

/-- Modal depth of a negation equals that of its body. -/
@[simp] theorem modalDepth_neg {R : Type r} (φ : Formula R) :
    φ.neg.modalDepth = φ.modalDepth := by
  conv_lhs => unfold modalDepth

/-- Modal depth of a conjunction is the maximum of the two modal depths. -/
@[simp] theorem modalDepth_and {R : Type r} (φ ψ : Formula R) :
    (φ.and ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by
  conv_lhs => unfold modalDepth

/-- Modal depth of an existential formula equals that of its body. -/
@[simp] theorem modalDepth_ex {R : Type r} (x : ℕ) (φ : Formula R) :
    (φ.ex x).modalDepth = φ.modalDepth := by
  conv_lhs => unfold modalDepth

/-- Modal depth of a diamond formula is the successor of its body's modal depth. -/
@[simp] theorem modalDepth_dia {R : Type r} (φ : Formula R) :
    φ.dia.modalDepth = φ.modalDepth + 1 := by
  conv_lhs => unfold modalDepth

/-- Constant-domain relative truth $\langle W, R, I, D_0 \rangle, g, u \models^d \varphi$ in the
deep embedding. -/
def RelativeTruthD {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) : Formula Sig → Prop
  | .atm r x y => (g x, g y) ∈ I r u
  | .neg φ => ¬ φ.RelativeTruthD W R I D₀ g u
  | .and φ ψ => φ.RelativeTruthD W R I D₀ g u ∧ ψ.RelativeTruthD W R I D₀ g u
  | .ex x φ => ∃ d ∈ D₀, φ.RelativeTruthD W R I D₀ (Function.update g x d) u
  | .dia φ => ∃ v ∈ W, (u, v) ∈ R ∧ φ.RelativeTruthD W R I D₀ g v

/-- Relative truth clause for binary relation atoms. -/
@[simp]
theorem relativeTruthD_atm {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (r : Sig) (x y : ℕ) :
    (atm r x y).RelativeTruthD W R I D₀ g u ↔ (g x, g y) ∈ I r u := Iff.rfl

/-- Relative truth clause for negation. -/
@[simp]
theorem relativeTruthD_neg {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ : Formula Sig) :
    φ.neg.RelativeTruthD W R I D₀ g u ↔ ¬ φ.RelativeTruthD W R I D₀ g u := Iff.rfl

/-- Relative truth clause for conjunction. -/
@[simp]
theorem relativeTruthD_and {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ ψ : Formula Sig) :
    (φ.and ψ).RelativeTruthD W R I D₀ g u ↔
      φ.RelativeTruthD W R I D₀ g u ∧ ψ.RelativeTruthD W R I D₀ g u := Iff.rfl

/-- Relative truth clause for existential quantification. -/
@[simp]
theorem relativeTruthD_ex {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (x : ℕ) (φ : Formula Sig) :
    (φ.ex x).RelativeTruthD W R I D₀ g u ↔
      ∃ d ∈ D₀, φ.RelativeTruthD W R I D₀ (Function.update g x d) u := Iff.rfl

/-- Relative truth clause for modal possibility $\Diamond^d$. -/
@[simp]
theorem relativeTruthD_dia {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ : Formula Sig) :
    φ.dia.RelativeTruthD W R I D₀ g u ↔
      ∃ v ∈ W, (u, v) ∈ R ∧ φ.RelativeTruthD W R I D₀ g v := Iff.rfl

/-- Relative truth clause for derived disjunction $\lor^d$. -/
@[simp]
theorem relativeTruthD_or {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ ψ : Formula Sig) :
    (φ.or ψ).RelativeTruthD W R I D₀ g u ↔
      φ.RelativeTruthD W R I D₀ g u ∨ ψ.RelativeTruthD W R I D₀ g u := by
  simp only [or_def, relativeTruthD_neg, relativeTruthD_and]
  tauto

/-- Relative truth clause for derived implication $\supset^d$. -/
@[simp]
theorem relativeTruthD_imp {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ ψ : Formula Sig) :
    (φ.imp ψ).RelativeTruthD W R I D₀ g u ↔
      (φ.RelativeTruthD W R I D₀ g u → ψ.RelativeTruthD W R I D₀ g u) := by
  simp only [imp_def, relativeTruthD_or, relativeTruthD_neg]
  tauto

/-- Relative truth clause for derived universal quantification $\forall^d$. -/
@[simp]
theorem relativeTruthD_all {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (x : ℕ) (φ : Formula Sig) :
    (φ.all x).RelativeTruthD W R I D₀ g u ↔
      ∀ d ∈ D₀, φ.RelativeTruthD W R I D₀ (Function.update g x d) u := by
  simp [all_def]

/-- Relative truth clause for derived necessity $\Box^d$. -/
@[simp]
theorem relativeTruthD_box {w : Type u} {D : Type v} {Sig : Type r} (W : Set w) (R : SetRel w w)
    (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (φ : Formula Sig) :
    φ.box.RelativeTruthD W R I D₀ g u ↔
      ∀ v ∈ W, (u, v) ∈ R → φ.RelativeTruthD W R I D₀ g v := by
  simp only [box_def, relativeTruthD_neg, relativeTruthD_dia]
  push Not
  rfl

/-- Deep validity $\models^d \varphi$ over world carrier `w` and individual carrier `D`: truth in
every Kripke model, every `D₀`-valued assignment, and every world in `W`. -/
def ValD {Sig : Type r} (w : Type u) (D : Type v) (φ : Formula Sig) : Prop :=
  ∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
    (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, φ.RelativeTruthD W R I D₀ g u

/-- Definitional expansion of `Formula.ValD`. -/
lemma valD_def {Sig : Type r} (w : Type u) (D : Type v) (φ : Formula Sig) :
    φ.ValD w D =
      (∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
        (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, φ.RelativeTruthD W R I D₀ g u) := by
  unfold ValD
  rfl

/-- Characterization of `Formula.ValD`. -/
@[simp]
theorem valD_iff {Sig : Type r} {w : Type u} {D : Type v} {φ : Formula Sig} :
    φ.ValD w D ↔
      ∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
        (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, φ.RelativeTruthD W R I D₀ g u := Iff.rfl

/-- Auxiliary full-domain deep validity $\models^{d'} \varphi$, restricting to `W = Set.univ` and
`D₀ = Set.univ`. -/
def ValD' {Sig : Type r} (w : Type u) (D : Type v) (φ : Formula Sig) : Prop :=
  ∀ (R : SetRel w w) (I : Sig → w → SetRel D D) (g : ℕ → D) (u : w),
    φ.RelativeTruthD Set.univ R I Set.univ g u

/-- Definitional expansion of `Formula.ValD'`. -/
lemma valD'_def {Sig : Type r} (w : Type u) (D : Type v) (φ : Formula Sig) :
    φ.ValD' w D =
      (∀ (R : SetRel w w) (I : Sig → w → SetRel D D) (g : ℕ → D) (u : w),
        φ.RelativeTruthD Set.univ R I Set.univ g u) := by
  unfold ValD'
  rfl

/-- Characterization of `Formula.ValD'`. -/
@[simp]
theorem valD'_iff {Sig : Type r} {w : Type u} {D : Type v} {φ : Formula Sig} :
    φ.ValD' w D ↔
      ∀ (R : SetRel w w) (I : Sig → w → SetRel D D) (g : ℕ → D) (u : w),
        φ.RelativeTruthD Set.univ R I Set.univ g u := Iff.rfl

/-- General deep validity implies auxiliary full-domain deep validity. -/
theorem valD_imp_valD' {Sig : Type r} {w : Type u} {D : Type v} {φ : Formula Sig}
    (h : φ.ValD w D) : φ.ValD' w D :=
  fun R I g u ↦ h Set.univ R I Set.univ g (fun _ ↦ Set.mem_univ _) u (Set.mem_univ u)

/-- Adding an explicit world-nonemptiness premise leaves deep validity invariant. -/
theorem valD_iff_nonemptyW {Sig : Type r} (w : Type u) (D : Type v) (φ : Formula Sig) :
    φ.ValD w D ↔
      ∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
        W.Nonempty → (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, φ.RelativeTruthD W R I D₀ g u := by
  constructor
  · intro h W R I D₀ g _ hg u hu
    exact h W R I D₀ g hg u hu
  · intro h W R I D₀ g hg u hu
    exact h W R I D₀ g ⟨u, hu⟩ hg u hu

/-- Adding an explicit domain-nonemptiness premise leaves deep validity invariant. -/
theorem valD_iff_nonemptyD {Sig : Type r} (w : Type u) (D : Type v) (φ : Formula Sig) :
    φ.ValD w D ↔
      ∀ (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D),
        D₀.Nonempty → (∀ x : ℕ, g x ∈ D₀) → ∀ u ∈ W, φ.RelativeTruthD W R I D₀ g u := by
  constructor
  · intro h W R I D₀ g _ hg u hu
    exact h W R I D₀ g hg u hu
  · intro h W R I D₀ g hg u hu
    exact h W R I D₀ g ⟨g 0, hg 0⟩ hg u hu

private def toTokens {R : Type r} : Formula R → List (ℕ ⊕ R)
  | .atm r x y => [.inl 0, .inr r, .inl x, .inl y]
  | .neg φ => .inl 1 :: toTokens φ
  | .and φ ψ => .inl 2 :: (toTokens φ ++ toTokens ψ)
  | .ex x φ => .inl 3 :: .inl x :: toTokens φ
  | .dia φ => .inl 4 :: toTokens φ

private theorem toTokens_append_inj {R : Type r} :
    ∀ {φ₁ φ₂ : Formula R} {r₁ r₂ : List (ℕ ⊕ R)},
      toTokens φ₁ ++ r₁ = toTokens φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | .atm r x y, .atm r' x' y', _, _, h => by
    simp only [toTokens, List.cons_append, List.nil_append, List.cons.injEq, Sum.inr.injEq,
      Sum.inl.injEq] at h
    rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .neg φ₁, .neg φ₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq] at h
    rcases toTokens_append_inj h.2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .and φ₁ ψ₁, .and φ₂ ψ₂, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, List.append_assoc] at h
    rcases toTokens_append_inj h.2 with ⟨rfl, hψ⟩
    rcases toTokens_append_inj hψ with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .ex x₁ φ₁, .ex x₂ φ₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
    rcases h with ⟨_, rfl, hφ⟩
    rcases toTokens_append_inj hφ with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .dia φ₁, .dia φ₂, _, _, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq] at h
    rcases toTokens_append_inj h.2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .atm _ _ _, .neg _, _, _, h => by simp [toTokens] at h
  | .atm _ _ _, .and _ _, _, _, h => by simp [toTokens] at h
  | .atm _ _ _, .ex _ _, _, _, h => by simp [toTokens] at h
  | .atm _ _ _, .dia _, _, _, h => by simp [toTokens] at h
  | .neg _, .atm _ _ _, _, _, h => by simp [toTokens] at h
  | .neg _, .and _ _, _, _, h => by simp [toTokens] at h
  | .neg _, .ex _ _, _, _, h => by simp [toTokens] at h
  | .neg _, .dia _, _, _, h => by simp [toTokens] at h
  | .and _ _, .atm _ _ _, _, _, h => by simp [toTokens] at h
  | .and _ _, .neg _, _, _, h => by simp [toTokens] at h
  | .and _ _, .ex _ _, _, _, h => by simp [toTokens] at h
  | .and _ _, .dia _, _, _, h => by simp [toTokens] at h
  | .ex _ _, .atm _ _ _, _, _, h => by simp [toTokens] at h
  | .ex _ _, .neg _, _, _, h => by simp [toTokens] at h
  | .ex _ _, .and _ _, _, _, h => by simp [toTokens] at h
  | .ex _ _, .dia _, _, _, h => by simp [toTokens] at h
  | .dia _, .atm _ _ _, _, _, h => by simp [toTokens] at h
  | .dia _, .neg _, _, _, h => by simp [toTokens] at h
  | .dia _, .and _ _, _, _, h => by simp [toTokens] at h
  | .dia _, .ex _ _, _, _, h => by simp [toTokens] at h

/-- The type `Formula R` of deep FML formulas is countable whenever `R` is countable. -/
instance instCountable {R : Type r} [Countable R] : Countable (Formula R) := by
  refine Function.Injective.countable (f := toTokens) fun φ₁ φ₂ h ↦ ?_
  have h' : toTokens φ₁ ++ [] = toTokens φ₂ ++ [] := by simpa using h
  exact (toTokens_append_inj h').1

end Formula

/-- Deep FML syntax over the alternative $\{\supset, \bot\}$ Boolean base. -/
inductive ImpBotFormula (R : Type r) : Type r
  | atm (r : R) (x y : ℕ) : ImpBotFormula R
  | bot : ImpBotFormula R
  | imp (φ ψ : ImpBotFormula R) : ImpBotFormula R
  | ex (x : ℕ) (φ : ImpBotFormula R) : ImpBotFormula R
  | dia (φ : ImpBotFormula R) : ImpBotFormula R
  deriving DecidableEq, Repr

/-- Constant-domain relative truth for `ImpBotFormula`. -/
def ImpBotFormula.RelativeTruth {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    ImpBotFormula Sig → Prop
  | .atm r x y => (g x, g y) ∈ I r u
  | .bot => False
  | .imp φ ψ => φ.RelativeTruth W R I D₀ g u → ψ.RelativeTruth W R I D₀ g u
  | .ex x φ => ∃ d ∈ D₀, φ.RelativeTruth W R I D₀ (Function.update g x d) u
  | .dia φ => ∃ v ∈ W, (u, v) ∈ R ∧ φ.RelativeTruth W R I D₀ g v

/-- Relative truth clause for `ImpBotFormula.atm`. -/
@[simp]
theorem ImpBotFormula.relativeTruth_atm {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (r : Sig)
    (x y : ℕ) :
    (ImpBotFormula.atm r x y).RelativeTruth W R I D₀ g u ↔ (g x, g y) ∈ I r u := Iff.rfl

/-- Relative truth clause for `ImpBotFormula.bot`. -/
@[simp]
theorem ImpBotFormula.relativeTruth_bot {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) :
    (ImpBotFormula.bot : ImpBotFormula Sig).RelativeTruth W R I D₀ g u ↔ False := Iff.rfl

/-- Relative truth clause for `ImpBotFormula.imp`. -/
@[simp]
theorem ImpBotFormula.relativeTruth_imp {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
    (φ ψ : ImpBotFormula Sig) :
    (φ.imp ψ).RelativeTruth W R I D₀ g u ↔
      (φ.RelativeTruth W R I D₀ g u → ψ.RelativeTruth W R I D₀ g u) := Iff.rfl

/-- Relative truth clause for `ImpBotFormula.ex`. -/
@[simp]
theorem ImpBotFormula.relativeTruth_ex {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (x : ℕ)
    (φ : ImpBotFormula Sig) :
    (φ.ex x).RelativeTruth W R I D₀ g u ↔
      ∃ d ∈ D₀, φ.RelativeTruth W R I D₀ (Function.update g x d) u := Iff.rfl

/-- Relative truth clause for `ImpBotFormula.dia`. -/
@[simp]
theorem ImpBotFormula.relativeTruth_dia {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
    (φ : ImpBotFormula Sig) :
    φ.dia.RelativeTruth W R I D₀ g u ↔
      ∃ v ∈ W, (u, v) ∈ R ∧ φ.RelativeTruth W R I D₀ g v := Iff.rfl

/-- Translation from the $\{\neg, \land\}$ deep base `Formula` to the $\{\supset, \bot\}$ base
`ImpBotFormula`. -/
def Formula.toImpBot {R : Type r} : Formula R → ImpBotFormula R
  | .atm r x y => .atm r x y
  | .neg φ => φ.toImpBot.imp .bot
  | .and φ ψ => (φ.toImpBot.imp (ψ.toImpBot.imp .bot)).imp .bot
  | .ex x φ => .ex x φ.toImpBot
  | .dia φ => .dia φ.toImpBot

/-- Translation from the $\{\supset, \bot\}$ base `ImpBotFormula` to `Formula`. -/
noncomputable def ImpBotFormula.toFormula {R : Type r} [Nonempty R] :
    ImpBotFormula R → Formula R
  | .atm r x y => Formula.atm r x y
  | .bot =>
    let r₀ := Classical.arbitrary R
    (Formula.atm r₀ 0 0).and (Formula.atm r₀ 0 0).neg
  | .imp φ ψ => φ.toFormula.imp ψ.toFormula
  | .ex x φ => .ex x φ.toFormula
  | .dia φ => .dia φ.toFormula

/-- Pointwise preservation of deep relative truth under translation from $\{\neg, \land\}$ to
$\{\supset, \bot\}$. -/
theorem relativeTruthD_toImpBot_iff {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
    (φ : Formula Sig) :
    φ.toImpBot.RelativeTruth W R I D₀ g u ↔ φ.RelativeTruthD W R I D₀ g u := by
  induction φ generalizing g u with
  | atm r x y => simp [Formula.toImpBot]
  | neg φ ih => simp [Formula.toImpBot, ih]
  | and φ ψ ihφ ihψ =>
    simp only [Formula.toImpBot, ImpBotFormula.relativeTruth_imp, ImpBotFormula.relativeTruth_bot,
      ihφ, ihψ, Formula.relativeTruthD_and]
    tauto
  | ex x φ ih =>
    simp only [Formula.toImpBot, ImpBotFormula.relativeTruth_ex, Formula.relativeTruthD_ex]
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ ih (Function.update g x d) u
  | dia φ ih =>
    simp only [Formula.toImpBot, ImpBotFormula.relativeTruth_dia, Formula.relativeTruthD_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih g v

/-- Pointwise preservation of deep relative truth under translation from $\{\supset, \bot\}$ to
$\{\neg, \land\}$. -/
theorem relativeTruthIB_ofImpBot_iff {w : Type u} {D : Type v} {Sig : Type r} [Nonempty Sig]
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w)
    (φ : ImpBotFormula Sig) :
    φ.toFormula.RelativeTruthD W R I D₀ g u ↔ φ.RelativeTruth W R I D₀ g u := by
  induction φ generalizing g u with
  | atm r x y => simp [ImpBotFormula.toFormula]
  | bot => simp [ImpBotFormula.toFormula]
  | imp φ ψ ihφ ihψ => simp [ImpBotFormula.toFormula, ihφ, ihψ]
  | ex x φ ih =>
    simp only [ImpBotFormula.toFormula, Formula.relativeTruthD_ex, ImpBotFormula.relativeTruth_ex]
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ ih (Function.update g x d) u
  | dia φ ih =>
    simp only [ImpBotFormula.toFormula, Formula.relativeTruthD_dia, ImpBotFormula.relativeTruth_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih g v

end Papers.arxiv_2607_10880
