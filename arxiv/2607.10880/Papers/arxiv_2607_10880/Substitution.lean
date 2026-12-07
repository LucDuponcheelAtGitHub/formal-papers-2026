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

public import Papers.arxiv_2607_10880.Deep
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Insert

/-!
# Substitution Machinery and Size-Based Induction for Deep FML

Develops the first-order variable-binding and capture-avoiding substitution infrastructure for deep
FML formulas (`arXiv:2607.10880v2`, §7 and Appendix): free and bound variable predicates, finite
free-variable sets, fresh variable generation, assignment coincidence and irrelevance, substitution,
size-based induction principles, substitutability, alphabetic renaming, the substitution lemma, and
safe substitution.

## Main declarations

- `Papers.«arxiv-2607.10880».Formula.isFree`, `freeVars`, `isBound`, `notIn`, `fresh`: syntactic
  variable occurrence predicates, finite free-variable set, and fresh variable function.
- `Papers.«arxiv-2607.10880».Formula.relativeTruthD_eq_of_eqOn_freeVars`,
  `relativeTruthD_update_of_not_isFree`: coincidence and irrelevance of variable assignments.
- `Papers.«arxiv-2607.10880».Formula.subst`, `sInduct`, `qInduct`, `isSubstFor`,
  `substitutionLemma`: syntactic variable substitution, size-based induction principles,
  substitutability, and the substitution lemma.
- `Papers.«arxiv-2607.10880».Formula.renForSubst`, `renSubst`,
  `relativeTruthD_renSubst`: alphabetic renaming and safe capture-avoiding substitution.

## Source correspondence

- `MinFMLinHOL_deep_subst_lemma.thy` (Figures `fig:MinFMLinHOL_deep_subst_lemma_1` and
  `fig:MinFMLinHOL_deep_subst_lemma_2`): `isFree`, `isBound`, `notIn`, `fresh`, `L5`–`L9`, `L12`,
  `subst`, `L13`, `L14`, `L16`, `sInduct`, `qInduct`, `isSubstFor`, `substitutionLemma`,
  `renForSubst`, `L17`–`L22`, `L26`, `renSubst`, `L27`, `L28`.
- `MinFMLinHOL_ElementarySubstructure.thy` (lines 27–32):
  `relativeTruthD_eq_of_eqOn_freeVars` (`L1`), `freeVars` (`finite_frees`).
-/

public section

namespace Papers.arxiv_2607_10880

namespace Formula

universe u v r

/-- Free-variable occurrence predicate for deep FML formulas. -/
def isFree {R : Type r} (x : ℕ) : Formula R → Prop
  | .atm _ u v => x = u ∨ x = v
  | .neg φ => φ.isFree x
  | .and φ ψ => φ.isFree x ∨ ψ.isFree x
  | .ex y φ => φ.isFree x ∧ x ≠ y
  | .dia φ => φ.isFree x

/-- Free variables of an atom. -/
@[simp] theorem isFree_atm {R : Type r} (x : ℕ) (rel : R) (u v : ℕ) :
    (atm rel u v).isFree x ↔ x = u ∨ x = v := Iff.rfl

/-- Free variables of a negation. -/
@[simp] theorem isFree_neg {R : Type r} (x : ℕ) (φ : Formula R) :
    φ.neg.isFree x ↔ φ.isFree x := Iff.rfl

/-- Free variables of a conjunction. -/
@[simp] theorem isFree_and {R : Type r} (x : ℕ) (φ ψ : Formula R) :
    (φ.and ψ).isFree x ↔ φ.isFree x ∨ ψ.isFree x := Iff.rfl

/-- Free variables of an existential quantification. -/
@[simp] theorem isFree_ex {R : Type r} (x y : ℕ) (φ : Formula R) :
    (φ.ex y).isFree x ↔ φ.isFree x ∧ x ≠ y := Iff.rfl

/-- Free variables of a modal diamond. -/
@[simp] theorem isFree_dia {R : Type r} (x : ℕ) (φ : Formula R) :
    φ.dia.isFree x ↔ φ.isFree x := Iff.rfl

/-- Decidability of `Formula.isFree`. -/
instance instDecidableIsFree {R : Type r} (x : ℕ) : (φ : Formula R) → Decidable (φ.isFree x)
  | .atm rel u v => decidable_of_iff (x = u ∨ x = v) (isFree_atm x rel u v).symm
  | .neg φ => @decidable_of_iff _ _ (isFree_neg x φ).symm (instDecidableIsFree x φ)
  | .and φ ψ =>
    @decidable_of_iff _ _ (isFree_and x φ ψ).symm
      (@instDecidableOr _ _ (instDecidableIsFree x φ) (instDecidableIsFree x ψ))
  | .ex y φ =>
    @decidable_of_iff _ _ (isFree_ex x y φ).symm
      (@instDecidableAnd _ _ (instDecidableIsFree x φ) (inferInstanceAs (Decidable (x ≠ y))))
  | .dia φ => @decidable_of_iff _ _ (isFree_dia x φ).symm (instDecidableIsFree x φ)

/-- Finite set of free variables of a deep FML formula. -/
def freeVars {R : Type r} : Formula R → Finset ℕ
  | .atm _ u v => {u, v}
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex y φ => φ.freeVars.erase y
  | .dia φ => φ.freeVars

/-- Membership in `Formula.freeVars` characterizes `Formula.isFree`. -/
@[simp]
theorem mem_freeVars_iff {R : Type r} {x : ℕ} {φ : Formula R} :
    x ∈ φ.freeVars ↔ φ.isFree x := by
  induction φ with
  | atm rel u v => simp [freeVars]
  | neg φ ih => simpa [freeVars] using ih
  | and φ ψ ihφ ihψ => simp [freeVars, ihφ, ihψ]
  | ex y φ ih => simp [freeVars, ih, and_comm]
  | dia φ ih => simpa [freeVars] using ih

/-- Bound-variable occurrence predicate for deep FML formulas. -/
def isBound {R : Type r} (x : ℕ) : Formula R → Prop
  | .atm _ _ _ => False
  | .neg φ => φ.isBound x
  | .and φ ψ => φ.isBound x ∨ ψ.isBound x
  | .ex y φ => x = y ∨ φ.isBound x
  | .dia φ => φ.isBound x

/-- No variable is bound in an atom. -/
@[simp] theorem isBound_atm {R : Type r} (x : ℕ) (rel : R) (u v : ℕ) :
    (atm rel u v).isBound x ↔ False := Iff.rfl

/-- Bound variables of a negation. -/
@[simp] theorem isBound_neg {R : Type r} (x : ℕ) (φ : Formula R) :
    φ.neg.isBound x ↔ φ.isBound x := Iff.rfl

/-- Bound variables of a conjunction. -/
@[simp] theorem isBound_and {R : Type r} (x : ℕ) (φ ψ : Formula R) :
    (φ.and ψ).isBound x ↔ φ.isBound x ∨ ψ.isBound x := Iff.rfl

/-- Bound variables of an existential quantification. -/
@[simp] theorem isBound_ex {R : Type r} (x y : ℕ) (φ : Formula R) :
    (φ.ex y).isBound x ↔ x = y ∨ φ.isBound x := Iff.rfl

/-- Bound variables of a modal diamond. -/
@[simp] theorem isBound_dia {R : Type r} (x : ℕ) (φ : Formula R) :
    φ.dia.isBound x ↔ φ.isBound x := Iff.rfl

/-- Variable `x` occurs neither free nor bound in `φ`. -/
def notIn {R : Type r} (x : ℕ) (φ : Formula R) : Prop := ¬ φ.isFree x ∧ ¬ φ.isBound x

/-- Definitional expansion of `Formula.notIn`. -/
lemma notIn_def {R : Type r} (x : ℕ) (φ : Formula R) :
    φ.notIn x = (¬ φ.isFree x ∧ ¬ φ.isBound x) := by
  unfold notIn
  rfl

/-- Unfolding characterization of `Formula.notIn`. -/
@[simp]
theorem notIn_iff {R : Type r} (x : ℕ) (φ : Formula R) :
    φ.notIn x ↔ ¬ φ.isFree x ∧ ¬ φ.isBound x := Iff.rfl

/-- Fresh variable strictly greater than every variable occurring in `φ`. -/
def fresh {R : Type r} : Formula R → ℕ
  | .atm _ u v => max (u + 1) (v + 1)
  | .neg φ => φ.fresh
  | .and φ ψ => max φ.fresh ψ.fresh
  | .ex x φ => max (x + 1) φ.fresh
  | .dia φ => φ.fresh

/-- Fresh variable of an atom. -/
@[simp] theorem fresh_atm {R : Type r} (rel : R) (u v : ℕ) :
    (atm rel u v).fresh = max (u + 1) (v + 1) := by
  conv_lhs => unfold fresh

/-- Fresh variable of a negation. -/
@[simp] theorem fresh_neg {R : Type r} (φ : Formula R) : φ.neg.fresh = φ.fresh := by
  conv_lhs => unfold fresh

/-- Fresh variable of a conjunction. -/
@[simp] theorem fresh_and {R : Type r} (φ ψ : Formula R) :
    (φ.and ψ).fresh = max φ.fresh ψ.fresh := by
  conv_lhs => unfold fresh

/-- Fresh variable of an existential quantification. -/
@[simp] theorem fresh_ex {R : Type r} (x : ℕ) (φ : Formula R) :
    (φ.ex x).fresh = max (x + 1) φ.fresh := by
  conv_lhs => unfold fresh

/-- Fresh variable of a modal diamond. -/
@[simp] theorem fresh_dia {R : Type r} (φ : Formula R) : φ.dia.fresh = φ.fresh := by
  conv_lhs => unfold fresh

/-- Every bound variable of `φ` is strictly below `φ.fresh`. -/
theorem lt_fresh_of_isBound {R : Type r} {x : ℕ} {φ : Formula R} (h : φ.isBound x) :
    x < φ.fresh := by
  induction φ with
  | atm _ _ _ => simp at h
  | neg φ ih => exact ih h
  | and φ ψ ihφ ihψ =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ihφ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ihψ h) (le_max_right _ _)
  | ex y φ ih =>
    rcases h with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih h) (le_max_right _ _)
  | dia φ ih => exact ih h

/-- Every free variable of `φ` is strictly below `φ.fresh`. -/
theorem lt_fresh_of_isFree {R : Type r} {x : ℕ} {φ : Formula R} (h : φ.isFree x) :
    x < φ.fresh := by
  induction φ with
  | atm _ u v =>
    rcases h with rfl | rfl
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  | neg φ ih => exact ih h
  | and φ ψ ihφ ihψ =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ihφ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ihψ h) (le_max_right _ _)
  | ex y φ ih => exact lt_of_lt_of_le (ih h.1) (le_max_right _ _)
  | dia φ ih => exact ih h

/-- `φ.fresh` occurs neither free nor bound in `φ`. -/
theorem notIn_fresh {R : Type r} (φ : Formula R) : φ.notIn φ.fresh :=
  ⟨fun h ↦ Nat.lt_irrefl _ (lt_fresh_of_isFree h),
   fun h ↦ Nat.lt_irrefl _ (lt_fresh_of_isBound h)⟩

/-- Any variable at least `max φ.fresh ψ.fresh` is not free in `φ`. -/
theorem not_isFree_max_fresh {R : Type r} (φ ψ : Formula R) :
    ¬ φ.isFree (max φ.fresh ψ.fresh) :=
  fun h ↦ absurd (lt_fresh_of_isFree h) (not_lt_of_ge (le_max_left _ _))

/-- Any variable at least `max φ.fresh ψ.fresh` is not bound in `φ`. -/
theorem not_isBound_max_fresh {R : Type r} (φ ψ : Formula R) :
    ¬ φ.isBound (max φ.fresh ψ.fresh) :=
  fun h ↦ absurd (lt_fresh_of_isBound h) (not_lt_of_ge (le_max_left _ _))

/-- Coincidence of assignments: relative truth of `φ` depends only on the values of the variable
assignment on the free variables of `φ`. -/
theorem relativeTruthD_eq_of_eqOn_freeVars {w : Type u} {D : Type v} {Sig : Type r} {W : Set w}
    {R : SetRel w w} {I : Sig → w → SetRel D D} {D₀ : Set D} {g g' : ℕ → D} {u : w}
    {φ : Formula Sig} (hg : ∀ x : ℕ, φ.isFree x → g x = g' x) :
    φ.RelativeTruthD W R I D₀ g u ↔ φ.RelativeTruthD W R I D₀ g' u := by
  induction φ generalizing g g' u with
  | atm rel x y =>
    have hx : g x = g' x := hg x (by simp)
    have hy : g y = g' y := hg y (by simp)
    simp [hx, hy]
  | neg φ ih => simp [ih hg]
  | and φ ψ ihφ ihψ =>
    have hφ : ∀ x, φ.isFree x → g x = g' x := fun x hx ↦ hg x (Or.inl hx)
    have hψ : ∀ x, ψ.isFree x → g x = g' x := fun x hx ↦ hg x (Or.inr hx)
    simp [ihφ hφ, ihψ hψ]
  | ex y φ ih =>
    simp only [relativeTruthD_ex]
    refine exists_congr fun d ↦ and_congr_right fun _ ↦ ih fun x hx ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Function.update_of_ne hxy, hg x ⟨hx, hxy⟩]
  | dia φ ih =>
    simp only [relativeTruthD_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih hg

/-- Irrelevance of non-free variable updates for deep relative truth. -/
theorem relativeTruthD_update_of_not_isFree {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) {y : ℕ}
    (d : D) {φ : Formula Sig} (hy : ¬ φ.isFree y) :
    φ.RelativeTruthD W R I D₀ (Function.update g y d) u ↔
      φ.RelativeTruthD W R I D₀ g u := by
  refine relativeTruthD_eq_of_eqOn_freeVars fun x hx ↦ ?_
  have hne : x ≠ y := by rintro rfl; exact hy hx
  exact Function.update_of_ne hne d g

/-- Syntactic variable-for-variable substitution `[x ← z](φ)`. -/
def subst {R : Type r} (x z : ℕ) : Formula R → Formula R
  | .atm rel u v => .atm rel (if x = u then z else u) (if x = v then z else v)
  | .neg φ => .neg (φ.subst x z)
  | .and φ ψ => .and (φ.subst x z) (ψ.subst x z)
  | .ex y φ => if x = y then .ex y φ else .ex y (φ.subst x z)
  | .dia φ => .dia (φ.subst x z)

/-- Substitution clause for atoms. -/
@[simp] theorem subst_atm {R : Type r} (x z : ℕ) (rel : R) (u v : ℕ) :
    (atm rel u v).subst x z = atm rel (if x = u then z else u) (if x = v then z else v) := by
  conv_lhs => unfold subst

/-- Substitution clause for negation. -/
@[simp] theorem subst_neg {R : Type r} (x z : ℕ) (φ : Formula R) :
    φ.neg.subst x z = (φ.subst x z).neg := by
  conv_lhs => unfold subst

/-- Substitution clause for conjunction. -/
@[simp] theorem subst_and {R : Type r} (x z : ℕ) (φ ψ : Formula R) :
    (φ.and ψ).subst x z = (φ.subst x z).and (ψ.subst x z) := by
  conv_lhs => unfold subst

/-- Substitution clause for existential quantification. -/
@[simp] theorem subst_ex {R : Type r} (x z y : ℕ) (φ : Formula R) :
    (φ.ex y).subst x z = if x = y then φ.ex y else (φ.subst x z).ex y := by
  conv_lhs => unfold subst

/-- Substitution clause for modal diamond. -/
@[simp] theorem subst_dia {R : Type r} (x z : ℕ) (φ : Formula R) :
    φ.dia.subst x z = (φ.subst x z).dia := by
  conv_lhs => unfold subst

/-- Syntactic variable substitution preserves formula structural size. -/
@[simp]
theorem size_subst {R : Type r} (x z : ℕ) (φ : Formula R) : (φ.subst x z).size = φ.size := by
  induction φ with
  | atm _ _ _ => simp
  | neg φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex y φ ih => by_cases h : x = y <;> simp [h, ih]
  | dia φ ih => simp [ih]

/-- Substituting a variable for itself is the identity. -/
@[simp]
theorem subst_self {R : Type r} (x : ℕ) (φ : Formula R) : φ.subst x x = φ := by
  induction φ with
  | atm _ u v =>
    simp only [subst_atm]
    congr 1 <;> split_ifs <;> simp_all
  | neg φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex y φ ih => by_cases h : x = y <;> simp [h, ih]
  | dia φ ih => simp [ih]

/-- After substituting `x` for `a` with `a ≠ x`, `a` is no longer free in the result. -/
@[simp]
theorem not_isFree_subst {R : Type r} {a x : ℕ} (hax : a ≠ x) (φ : Formula R) :
    ¬ (φ.subst a x).isFree a := by
  induction φ with
  | atm _ u v =>
    simp only [subst_atm, isFree_atm]
    split_ifs <;> rintro (h | h) <;> simp_all
  | neg φ ih => simpa using ih
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex y φ ih =>
    by_cases hay : a = y
    · subst hay; simp
    · simp [hay, ih]
  | dia φ ih => simpa using ih

/-- Strong size-based induction principle for deep FML formulas. -/
theorem sInduct {R : Type r} {P : Formula R → Prop}
    (h_atm : ∀ (rel : R) (u v : ℕ), P (.atm rel u v))
    (h_neg : ∀ φ : Formula R, (∀ ψ : Formula R, ψ.size ≤ φ.size → P ψ) → P φ.neg)
    (h_and : ∀ φ ψ : Formula R, (∀ χ : Formula R, χ.size ≤ φ.size + ψ.size → P χ) → P (φ.and ψ))
    (h_ex : ∀ (y : ℕ) (φ : Formula R), (∀ ψ : Formula R, ψ.size ≤ φ.size → P ψ) → P (φ.ex y))
    (h_dia : ∀ φ : Formula R, (∀ ψ : Formula R, ψ.size ≤ φ.size → P ψ) → P φ.dia)
    (φ : Formula R) : P φ := by
  suffices h : ∀ (n : ℕ) (ψ : Formula R), ψ.size ≤ n → P ψ from h φ.size φ (le_refl _)
  intro n
  induction n with
  | zero =>
    intro ψ hψ
    exact absurd hψ (not_le_of_gt (size_pos ψ))
  | succ n ih =>
    intro ψ hψ
    cases ψ with
    | atm rel u v => exact h_atm rel u v
    | neg φ₀ =>
      refine h_neg φ₀ fun χ hχ ↦ ih χ (Nat.le_trans hχ ?_)
      simpa [size_neg] using hψ
    | and φ₁ φ₂ =>
      refine h_and φ₁ φ₂ fun χ hχ ↦ ih χ (Nat.le_trans hχ ?_)
      simpa [size_and] using hψ
    | ex y φ₀ =>
      refine h_ex y φ₀ fun χ hχ ↦ ih χ (Nat.le_trans hχ ?_)
      simpa [size_ex] using hψ
    | dia φ₀ =>
      refine h_dia φ₀ fun χ hχ ↦ ih χ (Nat.le_trans hχ ?_)
      simpa [size_dia] using hψ

/-- Hybrid induction principle: structural for propositional and modal constructors, size-based
for existential quantification. -/
theorem qInduct {R : Type r} {P : Formula R → Prop}
    (h_atm : ∀ (rel : R) (u v : ℕ), P (.atm rel u v))
    (h_neg : ∀ φ : Formula R, P φ → P φ.neg)
    (h_and : ∀ φ ψ : Formula R, P φ → P ψ → P (φ.and ψ))
    (h_ex : ∀ (y : ℕ) (φ : Formula R), (∀ ψ : Formula R, ψ.size ≤ φ.size → P ψ) → P (φ.ex y))
    (h_dia : ∀ φ : Formula R, P φ → P φ.dia)
    (φ : Formula R) : P φ := by
  refine sInduct h_atm ?_ ?_ h_ex ?_ φ
  · intro φ₀ ih; exact h_neg φ₀ (ih φ₀ (le_refl _))
  · intro φ₁ φ₂ ih
    exact h_and φ₁ φ₂ (ih φ₁ (Nat.le_add_right _ _)) (ih φ₂ (Nat.le_add_left _ _))
  · intro φ₀ ih; exact h_dia φ₀ (ih φ₀ (le_refl _))

/-- Substitutability predicate: variable `z` can replace free occurrences of `x` in `φ` without
variable capture. -/
def isSubstFor {R : Type r} (z x : ℕ) : Formula R → Prop
  | .atm _ _ _ => True
  | .neg φ => φ.isSubstFor z x
  | .and φ ψ => φ.isSubstFor z x ∧ ψ.isSubstFor z x
  | .ex y φ => y = x ∨ (¬ φ.isFree x ∨ y ≠ z) ∧ φ.isSubstFor z x
  | .dia φ => φ.isSubstFor z x

/-- Substitutability clause for atoms. -/
@[simp] theorem isSubstFor_atm {R : Type r} (z x : ℕ) (rel : R) (u v : ℕ) :
    (atm rel u v).isSubstFor z x ↔ True := Iff.rfl

/-- Substitutability clause for negation. -/
@[simp] theorem isSubstFor_neg {R : Type r} (z x : ℕ) (φ : Formula R) :
    φ.neg.isSubstFor z x ↔ φ.isSubstFor z x := Iff.rfl

/-- Substitutability clause for conjunction. -/
@[simp] theorem isSubstFor_and {R : Type r} (z x : ℕ) (φ ψ : Formula R) :
    (φ.and ψ).isSubstFor z x ↔ φ.isSubstFor z x ∧ ψ.isSubstFor z x := Iff.rfl

/-- Substitutability clause for existential quantification. -/
@[simp] theorem isSubstFor_ex {R : Type r} (z x y : ℕ) (φ : Formula R) :
    (φ.ex y).isSubstFor z x ↔ y = x ∨ (¬ φ.isFree x ∨ y ≠ z) ∧ φ.isSubstFor z x := Iff.rfl

/-- Substitutability clause for modal diamond. -/
@[simp] theorem isSubstFor_dia {R : Type r} (z x : ℕ) (φ : Formula R) :
    φ.dia.isSubstFor z x ↔ φ.isSubstFor z x := Iff.rfl

/-- Substitution lemma: when `z` is substitutable for `x` in `φ`, syntactic substitution
corresponds semantically to updating the assignment at `x` with `g z`. -/
@[simp]
theorem substitutionLemma {w : Type u} {D : Type v} {Sig : Type r} {W : Set w} {R : SetRel w w}
    {I : Sig → w → SetRel D D} {D₀ : Set D} {g : ℕ → D} {u : w} {z x : ℕ} {φ : Formula Sig}
    (h : φ.isSubstFor z x) :
    (φ.subst x z).RelativeTruthD W R I D₀ g u ↔
      φ.RelativeTruthD W R I D₀ (Function.update g x (g z)) u := by
  induction φ generalizing g u with
  | atm rel a b =>
    simp only [subst_atm, relativeTruthD_atm]
    have ha : g (if x = a then z else a) = Function.update g x (g z) a := by
      split_ifs with hxa
      · subst hxa; simp
      · rw [Function.update_of_ne (Ne.symm hxa)]
    have hb : g (if x = b then z else b) = Function.update g x (g z) b := by
      split_ifs with hxb
      · subst hxb; simp
      · rw [Function.update_of_ne (Ne.symm hxb)]
    rw [ha, hb]
  | neg φ ih => simp [ih h]
  | and φ ψ ihφ ihψ =>
    simp only [isSubstFor_and] at h
    simp [ihφ h.1, ihψ h.2]
  | ex y φ ih =>
    simp only [isSubstFor_ex] at h
    rcases h with rfl | ⟨hfree, hsub⟩
    · simp only [subst_ex, ↓reduceIte, relativeTruthD_ex, Function.update_idem]
    · by_cases heq : x = y
      · subst heq
        simp only [subst_ex, ↓reduceIte, relativeTruthD_ex, Function.update_idem]
      · simp only [subst_ex, heq, ↓reduceIte, relativeTruthD_ex]
        refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
        rw [ih hsub]
        rcases hfree with hnf | hyz
        · rw [Function.update_comm heq]
          rw [relativeTruthD_update_of_not_isFree (hy := hnf)]
          rw [relativeTruthD_update_of_not_isFree (hy := hnf)]
        · have hup : Function.update g y d z = g z := Function.update_of_ne (Ne.symm hyz) d g
          rw [hup, Function.update_comm (Ne.symm heq)]
  | dia φ ih =>
    simp only [subst_dia, relativeTruthD_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih h

/-- Alphabetic renaming preparing unrestricted capture-avoiding substitution of `z` for `x`. -/
noncomputable def renForSubst {R : Type r} (x z : ℕ) : Formula R → Formula R
  | .atm rel u v => .atm rel u v
  | .neg φ => .neg (φ.renForSubst x z)
  | .and φ ψ => .and (φ.renForSubst x z) (ψ.renForSubst x z)
  | .ex y φ =>
    if y = z ∧ φ.isFree x then
      let f := max φ.fresh (z + 1)
      .ex f ((φ.subst y f).renForSubst x z)
    else
      .ex y (φ.renForSubst x z)
  | .dia φ => .dia (φ.renForSubst x z)
termination_by φ => φ.size
decreasing_by
  all_goals simp [size_subst]
  all_goals omega

/-- Renaming clause for atoms. -/
@[simp] theorem renForSubst_atm {R : Type r} (x z : ℕ) (rel : R) (u v : ℕ) :
    (atm rel u v).renForSubst x z = atm rel u v := by
  rw [renForSubst]

/-- Renaming clause for negation. -/
@[simp] theorem renForSubst_neg {R : Type r} (x z : ℕ) (φ : Formula R) :
    φ.neg.renForSubst x z = (φ.renForSubst x z).neg := by
  rw [renForSubst]

/-- Renaming clause for conjunction. -/
@[simp] theorem renForSubst_and {R : Type r} (x z : ℕ) (φ ψ : Formula R) :
    (φ.and ψ).renForSubst x z = (φ.renForSubst x z).and (ψ.renForSubst x z) := by
  rw [renForSubst]

/-- Renaming clause for existential quantification. -/
@[simp] theorem renForSubst_ex {R : Type r} (x z y : ℕ) (φ : Formula R) :
    (φ.ex y).renForSubst x z =
      if y = z ∧ φ.isFree x then
        let f := max φ.fresh (z + 1)
        (φ.subst y f).renForSubst x z |>.ex f
      else
        (φ.renForSubst x z).ex y := by
  rw [renForSubst]

/-- Renaming clause for modal diamond. -/
@[simp] theorem renForSubst_dia {R : Type r} (x z : ℕ) (φ : Formula R) :
    φ.dia.renForSubst x z = (φ.renForSubst x z).dia := by
  rw [renForSubst]

/-- Alphabetic renaming preserves formula structural size. -/
@[simp]
theorem size_renForSubst {R : Type r} (x z : ℕ) (φ : Formula R) :
    (φ.renForSubst x z).size = φ.size := by
  induction φ using qInduct with
  | h_atm => simp
  | h_neg φ ih => simp [ih]
  | h_and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | h_ex y φ ih =>
    simp only [renForSubst_ex]
    split_ifs
    · have hih := ih (φ.subst y (max φ.fresh (z + 1))) (by simp)
      simp [hih]
    · simp [ih φ (le_refl _)]
  | h_dia φ ih => simp [ih]

/-- Any variable occurring neither free nor bound in `φ` is substitutable for any variable. -/
theorem isSubstFor_of_notIn {R : Type r} {α β : ℕ} {φ : Formula R} (h : φ.notIn α) :
    φ.isSubstFor α β := by
  induction φ with
  | atm _ _ _ => simp
  | neg φ ih => exact ih h
  | and φ ψ ihφ ihψ =>
    simp only [notIn_iff, isFree_and, isBound_and, not_or] at h
    exact ⟨ihφ ⟨h.1.1, h.2.1⟩, ihψ ⟨h.1.2, h.2.2⟩⟩
  | ex y φ ih =>
    simp only [notIn_iff, isFree_ex, isBound_ex, not_and, not_not, not_or] at h
    exact Or.inr ⟨Or.inr (Ne.symm h.2.1), ih ⟨fun hf ↦ absurd (h.1 hf) h.2.1, h.2.2⟩⟩
  | dia φ ih => exact ih h

/-- Substituting for `y ≠ x` preserves freeness of `x`. -/
theorem isFree_subst_of_ne {R : Type r} {x y z : ℕ} {ψ : Formula R} (hx : ψ.isFree x)
    (hyx : y ≠ x) :
    (ψ.subst y z).isFree x := by
  induction ψ with
  | atm _ u v =>
    rcases hx with rfl | rfl
    · simp [hyx]
    · simp [hyx]
  | neg φ ih => exact ih hx
  | and φ ψ ihφ ihψ =>
    rcases hx with h | h
    · exact Or.inl (ihφ h)
    · exact Or.inr (ihψ h)
  | ex w φ ih =>
    by_cases hyw : y = w
    · subst hyw; simpa using hx
    · simp [hyw, ih hx.1, hx.2]
  | dia φ ih => exact ih hx

/-- Alphabetic renaming preserves freeness of `x`. -/
@[simp]
theorem isFree_renForSubst {R : Type r} (x z : ℕ) (φ : Formula R) :
    (φ.renForSubst x z).isFree x ↔ φ.isFree x := by
  induction φ using qInduct with
  | h_atm => simp
  | h_neg φ ih => simp [ih]
  | h_and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | h_ex y φ ih =>
    simp only [renForSubst_ex]
    split_ifs with hcond
    · have hih := ih (φ.subst y (max φ.fresh (z + 1))) (by simp)
      simp only [isFree_ex, hih]
      by_cases hxy : x = y
      · subst hxy
        have hxf : x < max φ.fresh (z + 1) :=
          lt_of_lt_of_le (lt_fresh_of_isFree hcond.2) (le_max_left _ _)
        simp [not_isFree_subst (ne_of_lt hxf) φ]
      · have hxf : x < max φ.fresh (z + 1) :=
          lt_of_lt_of_le (lt_fresh_of_isFree hcond.2) (le_max_left _ _)
        have hf := isFree_subst_of_ne (z := max φ.fresh (z + 1)) hcond.2 (Ne.symm hxy)
        simp [hxy, hcond.2, hf, ne_of_lt hxf]
    · simp [ih φ (le_refl _)]
  | h_dia φ ih => simp [ih]

/-- Alphabetic renaming preserves deep relative truth at every model, assignment, and world. -/
theorem relativeTruthD_renForSubst {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (x z : ℕ)
    (φ : Formula Sig) :
    φ.RelativeTruthD W R I D₀ g u ↔ (φ.renForSubst x z).RelativeTruthD W R I D₀ g u := by
  induction φ using qInduct generalizing g u z with
  | h_atm => simp
  | h_neg φ ih => simp [ih g u z]
  | h_and φ ψ ihφ ihψ => simp [ihφ g u z, ihψ g u z]
  | h_ex y φ ih =>
    simp only [renForSubst_ex]
    split_ifs with hcond
    · simp only [relativeTruthD_ex]
      refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
      set f := max φ.fresh (z + 1)
      have hf_notIn : φ.notIn f := by
        refine ⟨fun h ↦ absurd (lt_fresh_of_isFree h) ?_,
                fun h ↦ absurd (lt_fresh_of_isBound h) ?_⟩ <;>
          exact not_lt_of_ge (le_max_left _ _)
      have hsub : φ.isSubstFor f y := isSubstFor_of_notIn hf_notIn
      have hyf : y ≠ f := by
        rcases hcond with ⟨rfl, _⟩
        exact ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      have hih := (ih (φ.subst y f) (by simp) (Function.update g f d) u z).symm
      rw [hih, substitutionLemma hsub]
      simp only [Function.update_self]
      rw [Function.update_comm (Ne.symm hyf)]
      exact (relativeTruthD_update_of_not_isFree W R I D₀ _ u _ hf_notIn.1).symm
    · simp only [relativeTruthD_ex]
      exact exists_congr fun d ↦ and_congr_right fun _ ↦ ih φ (le_refl _) _ u z
  | h_dia φ ih =>
    simp only [relativeTruthD_dia, renForSubst_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih g v z

/-- After alphabetic renaming, `z` is substitutable for `x`. -/
theorem isSubstFor_renForSubst {R : Type r} (x z : ℕ) (φ : Formula R) :
    (φ.renForSubst x z).isSubstFor z x := by
  induction φ using qInduct with
  | h_atm => simp
  | h_neg φ ih => simp [ih]
  | h_and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | h_ex y φ ih =>
    simp only [renForSubst_ex]
    split_ifs with hcond
    · simp only [isSubstFor_ex]
      right
      refine ⟨Or.inr ?_, ih _ (by simp)⟩
      exact ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    · simp only [isSubstFor_ex]
      right
      refine ⟨?_, ih φ (le_refl _)⟩
      by_cases hyz : y = z
      · left
        have hnf : ¬ φ.isFree x := fun hf ↦ hcond ⟨hyz, hf⟩
        simpa [isFree_renForSubst] using hnf
      · exact Or.inr hyz
  | h_dia φ ih => simp [ih]

/-- Syntactic variable substitution preserves bound occurrences. -/
@[simp]
theorem isBound_subst {R : Type r} (z x y : ℕ) (φ : Formula R) :
    (φ.subst x y).isBound z ↔ φ.isBound z := by
  induction φ with
  | atm _ _ _ => simp
  | neg φ ih => simpa using ih
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | ex w φ ih => by_cases h : x = w <;> simp [h, ih]
  | dia φ ih => simpa using ih

/-- Capture-avoiding safe substitution `[x ←ᵣ z](φ)`: renames potentially capturing binders and
then performs variable substitution. -/
noncomputable def renSubst {R : Type r} (x z : ℕ) (φ : Formula R) : Formula R :=
  (φ.renForSubst x z).subst x z

/-- Definitional expansion of `Formula.renSubst`. -/
lemma renSubst_def {R : Type r} (x z : ℕ) (φ : Formula R) :
    φ.renSubst x z = (φ.renForSubst x z).subst x z := by
  unfold renSubst
  rfl

/-- Safe substitution theorem: capture-avoiding syntactic substitution corresponds unconditionally
to updating the assignment at `x` with `g z`. -/
@[simp]
theorem relativeTruthD_renSubst {w : Type u} {D : Type v} {Sig : Type r} (W : Set w)
    (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) (g : ℕ → D) (u : w) (x z : ℕ)
    (φ : Formula Sig) :
    (φ.renSubst x z).RelativeTruthD W R I D₀ g u ↔
      φ.RelativeTruthD W R I D₀ (Function.update g x (g z)) u := by
  rw [renSubst_def, substitutionLemma (isSubstFor_renForSubst x z φ)]
  exact (relativeTruthD_renForSubst W R I D₀ (Function.update g x (g z)) u x z φ).symm

/-- Safe substitution preserves formula structural size. -/
@[simp]
theorem size_renSubst {R : Type r} (x z : ℕ) (φ : Formula R) :
    (φ.renSubst x z).size = φ.size := by
  rw [renSubst_def, size_subst, size_renForSubst]

end Formula

end Papers.arxiv_2607_10880
