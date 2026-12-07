module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmueller, Daniel Kirchner,
   "Monadic Second-Order Logic in HOL: Deep and Shallow with Automated Faithfulness (Extended
   Preprint)", arXiv:2609.07345 (v3), https://arxiv.org/abs/2609.07345. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2609_07345.Embeddings

/-!
# First-Order Substitution Machinery for Monadic Second-Order Logic

This module formalizes Part A (first-order variable machinery) of `MSOinHOL_deep_subst_lemma.thy`
and `rename_eval` from `MSOinHOL_subst_extras.thy` in `arXiv:2609.07345v3`, together with the
shared formula size and size-based induction principles `SInduct` and `QInduct`.

## Main declarations

- `Papers.arxiv_2609_07345.Formula.size`, `Papers.arxiv_2609_07345.Formula.sInduct`,
  `Papers.arxiv_2609_07345.Formula.qInduct`: syntactic formula size and the induction principles
  `SInduct` and `QInduct` recursing on both binders.
- `Papers.arxiv_2609_07345.isFree`, `Papers.arxiv_2609_07345.isBound`,
  `Papers.arxiv_2609_07345.occurs`, `Papers.arxiv_2609_07345.notIn`,
  `Papers.arxiv_2609_07345.fresh`: first-order occurrence predicates and fresh-variable bound
  function with companion lemmas `L5`--`L11`.
- `Papers.arxiv_2609_07345.fo_irrelevance` (`L12`): first-order irrelevance lemma.
- `Papers.arxiv_2609_07345.subst` (`Subst`), `Papers.arxiv_2609_07345.substitutable`
  (`SubstitutableForIn`), `Papers.arxiv_2609_07345.substitutionLemma` (`SubstitutionLemma`),
  and `Papers.arxiv_2609_07345.rename_eval`: variable-for-variable substitution and
  single-binder renaming (`L13`--`L16`, `L18`--`L19`, `L23`--`L24`, `L26`).
- `Papers.arxiv_2609_07345.renForSubst` (`ren_for_subst`), `Papers.arxiv_2609_07345.renSubst`
  (`ren_subst`): alphabetic renaming and capture-avoiding safe substitution with `L17`,
  `L20`--`L22`, `L27` (`renSubst_eval`), `L28` (`size_renSubst`), and `L29` (`exD_onto_iff`).

## Source correspondence

- `sec:subst`, `fig:MSOinHOL_deep_subst_lemma.thy.1`--`2` (`MSOinHOL_paper.tex:440-485, 1041-1054`):
  Part A first-order substitution apparatus (`is_free`, `is_bound`, `fresh`, `L5`--`L16`,
  `SInduct`, `QInduct`, `SubstitutableForIn`, `SubstitutionLemma`, `ren_for_subst`, `ren_subst`,
  `L17`--`L29`).
- `fig:MSOinHOL_subst_extras.thy` (`MSOinHOL_paper.tex:1063-1065`): `rename_eval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

/-! ## 1. Formula size and size-based induction (`SInduct`, `QInduct`) -/

namespace Formula

/-- Syntactic size of a deep MSO formula, assigning weight $1$ to each atomic formula and each
connective or quantifier constructor. -/
def size : Formula → ℕ
  | .atmD _ _ _ => 1
  | .prdD _ _ => 1
  | .negD φ => φ.size + 1
  | .andD φ ψ => φ.size + ψ.size + 1
  | .exD _ φ => φ.size + 1
  | .exD2 _ φ => φ.size + 1

@[simp, grind =]
theorem size_atmD (r : RelSym) (x y : FoVar) : (atmD r x y).size = 1 := rfl

@[simp, grind =]
theorem size_prdD (X : SoVar) (x : FoVar) : (prdD X x).size = 1 := rfl

@[simp, grind =]
theorem size_negD (φ : Formula) : (negD φ).size = φ.size + 1 := rfl

@[simp, grind =]
theorem size_andD (φ ψ : Formula) : (andD φ ψ).size = φ.size + ψ.size + 1 := rfl

@[simp, grind =]
theorem size_exD (x : FoVar) (φ : Formula) : (exD x φ).size = φ.size + 1 := rfl

@[simp, grind =]
theorem size_exD2 (X : SoVar) (φ : Formula) : (exD2 X φ).size = φ.size + 1 := rfl

/-- Every deep MSO formula has strictly positive syntactic size. -/
theorem size_pos (φ : Formula) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Size-based induction principle `SInduct` (`MSOinHOL_deep_subst_lemma.thy`) recursing on both
existential binders. -/
theorem sInduct {P : Formula → Prop}
    (hatm : ∀ r u v, P (.atmD r u v))
    (hprd : ∀ X z, P (.prdD X z))
    (hneg : ∀ φ, (∀ ψ, ψ.size ≤ φ.size → P ψ) → P (.negD φ))
    (hand : ∀ φ ψ, (∀ χ, χ.size ≤ φ.size + ψ.size → P χ) → P (.andD φ ψ))
    (hex : ∀ y φ, (∀ ψ, ψ.size ≤ φ.size → P ψ) → P (.exD y φ))
    (hex2 : ∀ Y φ, (∀ ψ, ψ.size ≤ φ.size → P ψ) → P (.exD2 Y φ))
    (φ : Formula) : P φ := by
  refine WellFounded.induction (measure Formula.size).wf φ (fun φ ih ↦ ?_)
  cases φ with
  | atmD r u v => exact hatm r u v
  | prdD X z => exact hprd X z
  | negD ψ => exact hneg ψ (fun χ hχ ↦ ih χ (by change χ.size < ψ.size + 1; omega))
  | andD ψ₁ ψ₂ =>
      exact hand ψ₁ ψ₂ (fun χ hχ ↦ ih χ (by change χ.size < ψ₁.size + ψ₂.size + 1; omega))
  | exD y ψ => exact hex y ψ (fun χ hχ ↦ ih χ (by change χ.size < ψ.size + 1; omega))
  | exD2 Y ψ => exact hex2 Y ψ (fun χ hχ ↦ ih χ (by change χ.size < ψ.size + 1; omega))

/-- Stronger induction principle `QInduct` (`MSOinHOL_deep_subst_lemma.thy`): structural on
propositional connectives and size-based on both existential binders. -/
theorem qInduct {P : Formula → Prop}
    (hatm : ∀ r u v, P (.atmD r u v))
    (hprd : ∀ X z, P (.prdD X z))
    (hneg : ∀ φ, P φ → P (.negD φ))
    (hand : ∀ φ ψ, P φ → P ψ → P (.andD φ ψ))
    (hex : ∀ y φ, (∀ ψ, ψ.size ≤ φ.size → P ψ) → P (.exD y φ))
    (hex2 : ∀ Y φ, (∀ ψ, ψ.size ≤ φ.size → P ψ) → P (.exD2 Y φ))
    (φ : Formula) : P φ :=
  sInduct hatm hprd
    (fun φ ih ↦ hneg φ (ih φ le_rfl))
    (fun φ ψ ih ↦ hand φ ψ (ih φ (Nat.le_add_right _ _)) (ih ψ (Nat.le_add_left _ _)))
    hex hex2 φ

end Formula

/-! ## 2. First-order occurrences, freshness, and irrelevance (`L5`--`L12`) -/

/-- First-order free variable predicate `is_free`: `isFree x φ` holds iff individual variable $x$
occurs free in $\varphi$. The second-order binder `exD2` is transparent. -/
def isFree (x : FoVar) : Formula → Prop
  | .atmD _ u v => x = u ∨ x = v
  | .prdD _ u => x = u
  | .negD φ => isFree x φ
  | .andD φ ψ => isFree x φ ∨ isFree x ψ
  | .exD y φ => isFree x φ ∧ x ≠ y
  | .exD2 _ φ => isFree x φ

@[simp, grind =]
theorem isFree_atmD (x : FoVar) (r : RelSym) (u v : FoVar) :
    isFree x (.atmD r u v) ↔ x = u ∨ x = v := Iff.rfl

@[simp, grind =]
theorem isFree_prdD (x : FoVar) (X : SoVar) (u : FoVar) :
    isFree x (.prdD X u) ↔ x = u := Iff.rfl

@[simp, grind =]
theorem isFree_negD (x : FoVar) (φ : Formula) :
    isFree x (.negD φ) ↔ isFree x φ := Iff.rfl

@[simp, grind =]
theorem isFree_andD (x : FoVar) (φ ψ : Formula) :
    isFree x (.andD φ ψ) ↔ isFree x φ ∨ isFree x ψ := Iff.rfl

@[simp, grind =]
theorem isFree_exD (x y : FoVar) (φ : Formula) :
    isFree x (.exD y φ) ↔ isFree x φ ∧ x ≠ y := Iff.rfl

@[simp, grind =]
theorem isFree_exD2 (x : FoVar) (X : SoVar) (φ : Formula) :
    isFree x (.exD2 X φ) ↔ isFree x φ := Iff.rfl

@[simp, grind =]
theorem isFree_orD (x : FoVar) (φ ψ : Formula) :
    isFree x (Formula.orD φ ψ) ↔ isFree x φ ∨ isFree x ψ := Iff.rfl

@[simp, grind =]
theorem isFree_impD (x : FoVar) (φ ψ : Formula) :
    isFree x (Formula.impD φ ψ) ↔ isFree x φ ∨ isFree x ψ := Iff.rfl

@[simp, grind =]
theorem isFree_iffD (x : FoVar) (φ ψ : Formula) :
    isFree x (Formula.iffD φ ψ) ↔ isFree x φ ∨ isFree x ψ := by
  simp [Formula.iffD_def]; tauto

@[simp, grind =]
theorem isFree_allD (x y : FoVar) (φ : Formula) :
    isFree x (Formula.allD y φ) ↔ isFree x φ ∧ x ≠ y := Iff.rfl

@[simp, grind =]
theorem isFree_allD2 (x : FoVar) (X : SoVar) (φ : Formula) :
    isFree x (Formula.allD2 X φ) ↔ isFree x φ := Iff.rfl

/-- Decidability of first-order free variable occurrences. -/
instance instDecidableIsFree (x : FoVar) : (φ : Formula) → Decidable (isFree x φ)
  | .atmD _ u v => inferInstanceAs (Decidable (x = u ∨ x = v))
  | .prdD _ u => inferInstanceAs (Decidable (x = u))
  | .negD φ => instDecidableIsFree x φ
  | .andD φ ψ =>
    @instDecidableOr _ _ (instDecidableIsFree x φ) (instDecidableIsFree x ψ)
  | .exD y φ =>
    @instDecidableAnd _ _ (instDecidableIsFree x φ) (inferInstanceAs (Decidable (x ≠ y)))
  | .exD2 _ φ => instDecidableIsFree x φ

/-- First-order bound variable predicate `is_bound`: `isBound x φ` holds iff individual variable
$x$ occurs bound by some `exD` binder in $\varphi$. -/
def isBound (x : FoVar) : Formula → Prop
  | .atmD _ _ _ => False
  | .prdD _ _ => False
  | .negD φ => isBound x φ
  | .andD φ ψ => isBound x φ ∨ isBound x ψ
  | .exD y φ => x = y ∨ isBound x φ
  | .exD2 _ φ => isBound x φ

@[simp, grind =]
theorem isBound_atmD (x : FoVar) (r : RelSym) (u v : FoVar) :
    isBound x (.atmD r u v) ↔ False := Iff.rfl

@[simp, grind =]
theorem isBound_prdD (x : FoVar) (X : SoVar) (u : FoVar) :
    isBound x (.prdD X u) ↔ False := Iff.rfl

@[simp, grind =]
theorem isBound_negD (x : FoVar) (φ : Formula) :
    isBound x (.negD φ) ↔ isBound x φ := Iff.rfl

@[simp, grind =]
theorem isBound_andD (x : FoVar) (φ ψ : Formula) :
    isBound x (.andD φ ψ) ↔ isBound x φ ∨ isBound x ψ := Iff.rfl

@[simp, grind =]
theorem isBound_exD (x y : FoVar) (φ : Formula) :
    isBound x (.exD y φ) ↔ x = y ∨ isBound x φ := Iff.rfl

@[simp, grind =]
theorem isBound_exD2 (x : FoVar) (X : SoVar) (φ : Formula) :
    isBound x (.exD2 X φ) ↔ isBound x φ := Iff.rfl

/-- First-order occurrence predicate `occurs`: $x$ occurs free or bound in $\varphi$. -/
def occurs (x : FoVar) (φ : Formula) : Prop :=
  isFree x φ ∨ isBound x φ

@[simp, grind =]
theorem occurs_iff (x : FoVar) (φ : Formula) :
    occurs x φ ↔ isFree x φ ∨ isBound x φ := Iff.rfl

/-- First-order non-occurrence predicate `not_in`: $x$ is neither free nor bound in $\varphi$. -/
def notIn (x : FoVar) (φ : Formula) : Prop :=
  ¬ isFree x φ ∧ ¬ isBound x φ

theorem notIn_def (x : FoVar) (φ : Formula) :
    notIn x φ = (¬ isFree x φ ∧ ¬ isBound x φ) := rfl

@[simp, grind =]
theorem notIn_iff (x : FoVar) (φ : Formula) :
    notIn x φ ↔ ¬ isFree x φ ∧ ¬ isBound x φ := Iff.rfl

/-- Fresh first-order variable bound `fresh` (`MSOinHOL_deep_subst_lemma.thy`): strictly larger
than every first-order variable occurring (free or bound) in $\varphi$. -/
def fresh : Formula → ℕ
  | .atmD _ u v => max (u + 1) (v + 1)
  | .prdD _ z => z + 1
  | .negD φ => fresh φ
  | .andD φ ψ => max (fresh φ) (fresh ψ)
  | .exD x φ => max (x + 1) (fresh φ)
  | .exD2 _ φ => fresh φ

@[simp, grind =]
theorem fresh_atmD (r : RelSym) (u v : FoVar) :
    fresh (.atmD r u v) = max (u + 1) (v + 1) := rfl

@[simp, grind =]
theorem fresh_prdD (X : SoVar) (z : FoVar) :
    fresh (.prdD X z) = z + 1 := rfl

@[simp, grind =]
theorem fresh_negD (φ : Formula) :
    fresh (.negD φ) = fresh φ := rfl

@[simp, grind =]
theorem fresh_andD (φ ψ : Formula) :
    fresh (.andD φ ψ) = max (fresh φ) (fresh ψ) := rfl

@[simp, grind =]
theorem fresh_exD (x : FoVar) (φ : Formula) :
    fresh (.exD x φ) = max (x + 1) (fresh φ) := rfl

@[simp, grind =]
theorem fresh_exD2 (Y : SoVar) (φ : Formula) :
    fresh (.exD2 Y φ) = fresh φ := rfl

/-- Lemma `L5` (`MSOinHOL_deep_subst_lemma.thy`): every bound first-order variable of $\varphi$ is
strictly smaller than `fresh φ`. -/
theorem lt_fresh_of_isBound {x : FoVar} {φ : Formula} (h : isBound x φ) :
    x < fresh φ := by
  induction φ with
  | atmD | prdD => cases h
  | negD φ ih => exact ih h
  | andD φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ih₁ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₂ h) (le_max_right _ _)
  | exD y φ ih =>
    rcases h with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih h) (le_max_right _ _)
  | exD2 Y φ ih => exact ih h

/-- Lemma `L6` (`MSOinHOL_deep_subst_lemma.thy`): every free first-order variable of $\varphi$ is
strictly smaller than `fresh φ`. -/
theorem lt_fresh_of_isFree {x : FoVar} {φ : Formula} (h : isFree x φ) :
    x < fresh φ := by
  induction φ with
  | atmD r u v =>
    rcases h with rfl | rfl
    · exact lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_right _ _)
  | prdD X u => subst h; exact Nat.lt_succ_self x
  | negD φ ih => exact ih h
  | andD φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ih₁ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₂ h) (le_max_right _ _)
  | exD y φ ih => exact lt_of_lt_of_le (ih h.1) (le_max_right _ _)
  | exD2 Y φ ih => exact ih h

/-- Any first-order variable $f \ge \mathrm{fresh}\,\varphi$ does not occur in $\varphi$. -/
theorem notIn_of_fresh_le {φ : Formula} {f : FoVar} (hf : fresh φ ≤ f) :
    notIn f φ :=
  ⟨fun h ↦ Nat.not_lt_of_ge hf (lt_fresh_of_isFree h),
   fun h ↦ Nat.not_lt_of_ge hf (lt_fresh_of_isBound h)⟩

/-- Lemma `L7` (`MSOinHOL_deep_subst_lemma.thy`): `fresh φ` does not occur in $\varphi$. -/
theorem fresh_notIn (φ : Formula) :
    notIn (fresh φ) φ :=
  notIn_of_fresh_le le_rfl

/-- Lemma `L8` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh φ) (fresh ψ)` is not free in
$\varphi$. -/
theorem max_fresh_not_isFree_left (φ ψ : Formula) :
    ¬ isFree (max (fresh φ) (fresh ψ)) φ :=
  (notIn_of_fresh_le (le_max_left (fresh φ) (fresh ψ))).1

/-- Lemma `L9` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh φ) (fresh ψ)` is not bound in
$\varphi$. -/
theorem max_fresh_not_isBound_left (φ ψ : Formula) :
    ¬ isBound (max (fresh φ) (fresh ψ)) φ :=
  (notIn_of_fresh_le (le_max_left (fresh φ) (fresh ψ))).2

/-- Lemma `L10` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh φ) (fresh ψ)` is not free in
$\psi$. -/
theorem max_fresh_not_isFree_right (φ ψ : Formula) :
    ¬ isFree (max (fresh φ) (fresh ψ)) ψ :=
  (notIn_of_fresh_le (le_max_right (fresh φ) (fresh ψ))).1

/-- Lemma `L11` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh φ) (fresh ψ)` is not bound in
$\psi$. -/
theorem max_fresh_not_isBound_right (φ ψ : Formula) :
    ¬ isBound (max (fresh φ) (fresh ψ)) ψ :=
  (notIn_of_fresh_le (le_max_right (fresh φ) (fresh ψ))).2

/-- Finite set of free first-order variables of a formula $\varphi$. -/
def freeFoVars : Formula → Finset FoVar
  | .atmD _ u v => {u, v}
  | .prdD _ u => {u}
  | .negD φ => freeFoVars φ
  | .andD φ ψ => freeFoVars φ ∪ freeFoVars ψ
  | .exD y φ => (freeFoVars φ).erase y
  | .exD2 _ φ => freeFoVars φ

@[simp, grind =]
theorem mem_freeFoVars {x : FoVar} {φ : Formula} :
    x ∈ freeFoVars φ ↔ isFree x φ := by
  induction φ with
  | atmD r u v => simp [freeFoVars]
  | prdD X u => simp [freeFoVars]
  | negD φ ih => simpa [freeFoVars] using ih
  | andD φ ψ ih₁ ih₂ => simp [freeFoVars, ih₁, ih₂]
  | exD y φ ih => simp [freeFoVars, ih, and_comm]
  | exD2 X φ ih => simpa [freeFoVars] using ih

/-- First-order irrelevance lemma `L12` (`MSOinHOL_deep_subst_lemma.thy`): updating a first-order
assignment at a variable $y$ not free in $\varphi$ does not affect truth. -/
theorem fo_irrelevance {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {x : FoVar} (d : D) {φ : Formula}
    (h : ¬ isFree x φ) :
    RelativeTruthD I domD domE (foUpdate g x d) G φ ↔ RelativeTruthD I domD domE g G φ := by
  induction φ generalizing g G with
  | atmD r u v =>
    simp only [isFree_atmD, not_or] at h
    simp [Ne.symm h.1, Ne.symm h.2]
  | prdD X u =>
    simp only [isFree_prdD] at h
    simp [Ne.symm h]
  | negD φ ih =>
    simp only [isFree_negD] at h
    simp [ih g G h]
  | andD φ ψ ih₁ ih₂ =>
    simp only [isFree_andD, not_or] at h
    simp [ih₁ g G h.1, ih₂ g G h.2]
  | exD y φ ih =>
    simp only [isFree_exD, not_and_or] at h
    apply exists_congr; intro e; apply and_congr_right; intro _
    rcases Decidable.em (x = y) with rfl | hxy
    · simp
    · have hfree : ¬ isFree x φ := h.resolve_right (not_not.mpr hxy)
      rw [foUpdate_comm g d e hxy]
      exact ih (foUpdate g y e) G hfree
  | exD2 X φ ih =>
    simp only [isFree_exD2] at h
    exact exists_congr (fun S ↦ and_congr_right (fun _ ↦ ih g (soUpdate G X S) h))

/-! ## 3. First-order substitution, substitutability, and `rename_eval`
(`L13`--`L19`, `L23`--`L26`) -/

/-- Variable-for-variable first-order substitution $[x \leftarrow z](\varphi)$ (`Subst`),
replacing free occurrences of individual variable $x$ by $z$. -/
def subst : Formula → FoVar → FoVar → Formula
  | .atmD r u v, x, z => .atmD r (if x = u then z else u) (if x = v then z else v)
  | .prdD X w, x, z => .prdD X (if x = w then z else w)
  | .negD φ, x, z => .negD (subst φ x z)
  | .andD φ ψ, x, z => .andD (subst φ x z) (subst ψ x z)
  | .exD y φ, x, z => if x = y then .exD y φ else .exD y (subst φ x z)
  | .exD2 Y φ, x, z => .exD2 Y (subst φ x z)

/-- Lemma `L13` (`MSOinHOL_deep_subst_lemma.thy`): substitution preserves formula size. -/
@[simp, grind =]
theorem size_subst (φ : Formula) (x z : FoVar) :
    (subst φ x z).size = φ.size := by
  induction φ with
  | atmD | prdD => rfl
  | negD φ ih => simp [subst, ih]
  | andD φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | exD y φ ih => dsimp [subst]; split_ifs <;> simp [ih]
  | exD2 Y φ ih => simp [subst, ih]

/-- Lemma `L14` (`MSOinHOL_deep_subst_lemma.thy`): substituting a variable for itself is the
identity. -/
@[simp, grind =]
theorem subst_self (φ : Formula) (x : FoVar) :
    subst φ x x = φ := by
  induction φ with
  | atmD r u v => dsimp [subst]; congr 1 <;> split_ifs <;> subst_vars <;> rfl
  | prdD X w => dsimp [subst]; congr 1; split_ifs <;> subst_vars <;> rfl
  | negD φ ih => simp [subst, ih]
  | andD φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | exD y φ ih => dsimp [subst]; split_ifs <;> simp [ih]
  | exD2 Y φ ih => simp [subst, ih]

/-- Lemma `L15` (`MSOinHOL_deep_subst_lemma.thy`): if $x \neq a$, then
$[a \leftarrow z]([a \leftarrow x](\varphi)) = [a \leftarrow x](\varphi)$. -/
theorem subst_subst_of_ne (φ : Formula) {x a : FoVar} (z : FoVar) (h : x ≠ a) :
    subst (subst φ a x) a z = subst φ a x := by
  induction φ with
  | atmD r u v =>
    dsimp [subst]
    congr 1 <;> split_ifs <;> simp_all
  | prdD X w =>
    dsimp [subst]
    congr 1; split_ifs <;> simp_all
  | negD φ ih => simp [subst, ih]
  | andD φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | exD y φ ih =>
    dsimp [subst]
    split_ifs with hay
    · simp [subst, hay]
    · simp [subst, hay, ih]
  | exD2 Y φ ih => simp [subst, ih]

/-- Lemma `L16` (`MSOinHOL_deep_subst_lemma.thy`): if $a \neq x$, then $a$ does not occur free in
$[a \leftarrow x](\varphi)$. -/
theorem not_isFree_subst_of_ne (φ : Formula) {a x : FoVar} (h : a ≠ x) :
    ¬ isFree a (subst φ a x) := by
  induction φ with
  | atmD r u v =>
    dsimp [subst]
    simp only [isFree_atmD]
    split_ifs <;> simp_all
  | prdD X w =>
    dsimp [subst]
    simp only [isFree_prdD]
    split_ifs <;> simp_all
  | negD φ ih => exact ih
  | andD φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | exD y φ ih =>
    dsimp [subst]
    split_ifs with hay
    · subst hay; simp
    · simp [ih]
  | exD2 Y φ ih => exact ih

/-- Lemma `L19` (`MSOinHOL_deep_subst_lemma.thy`): substituting $y \neq x$ preserves freeness of
$x$. -/
theorem isFree_subst_of_ne_left {x y : FoVar} (z : FoVar) {ψ : Formula}
    (hx : isFree x ψ) (hyx : y ≠ x) :
    isFree x (subst ψ y z) := by
  induction ψ with
  | atmD r u v =>
    dsimp [subst]
    rcases hx with rfl | rfl
    · left; simp [hyx]
    · right; simp [hyx]
  | prdD X w =>
    dsimp [subst]
    subst hx; simp [hyx]
  | negD φ ih => exact ih hx
  | andD φ₁ φ₂ ih₁ ih₂ =>
    rcases hx with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | exD w φ ih =>
    dsimp [subst]
    split_ifs with hyw
    · exact hx
    · exact ⟨ih hx.1, hx.2⟩
  | exD2 Y φ ih => exact ih hx

/-- Lemma `L24` (`MSOinHOL_deep_subst_lemma.thy`): substituting for a non-free variable leaves a
formula unchanged. -/
theorem subst_of_not_isFree {φ : Formula} {x : FoVar} (z : FoVar) (h : ¬ isFree x φ) :
    subst φ x z = φ := by
  induction φ with
  | atmD r u v =>
    simp only [isFree_atmD, not_or] at h
    simp [subst, h.1, h.2]
  | prdD X w =>
    simp only [isFree_prdD] at h
    simp [subst, h]
  | negD φ ih => simp [subst, ih h]
  | andD φ ψ ih₁ ih₂ =>
    simp only [isFree_andD, not_or] at h
    simp [subst, ih₁ h.1, ih₂ h.2]
  | exD y φ ih =>
    dsimp [subst]
    split_ifs with hxy
    · rfl
    · simp [ih (fun hx ↦ h ⟨hx, hxy⟩)]
  | exD2 Y φ ih => simp [subst, ih h]

/-- Lemma `L26` (`MSOinHOL_deep_subst_lemma.thy`): bound variables are unchanged by
substitution. -/
@[simp, grind =]
theorem isBound_subst (w : FoVar) (φ : Formula) (x z : FoVar) :
    isBound w (subst φ x z) ↔ isBound w φ := by
  induction φ with
  | atmD | prdD => rfl
  | negD φ ih => exact ih
  | andD φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | exD y φ ih => dsimp [subst]; split_ifs <;> simp [ih]
  | exD2 Y φ ih => exact ih

/-- First-order substitutability predicate `SubstitutableForIn`: `substitutable φ x z` holds iff
$z$ may safely replace free occurrences of $x$ in $\varphi$ without capture. -/
def substitutable : Formula → FoVar → FoVar → Prop
  | .atmD _ _ _, _, _ => True
  | .prdD _ _, _, _ => True
  | .negD φ, x, z => substitutable φ x z
  | .andD φ ψ, x, z => substitutable φ x z ∧ substitutable ψ x z
  | .exD y φ, x, z => y = x ∨ ((¬ isFree x φ ∨ y ≠ z) ∧ substitutable φ x z)
  | .exD2 _ φ, x, z => substitutable φ x z

/-- Lemma `L18` (`MSOinHOL_deep_subst_lemma.thy`): a variable not occurring in $\varphi$ is
substitutable for any variable in $\varphi$. -/
theorem substitutable_of_notIn {φ : Formula} (β : FoVar) {α : FoVar} (h : notIn α φ) :
    substitutable φ β α := by
  have hnb : ¬ isBound α φ := h.2
  clear h
  induction φ with
  | atmD | prdD => trivial
  | negD φ ih => exact ih hnb
  | andD φ ψ ih₁ ih₂ =>
    simp only [isBound_andD, not_or] at hnb
    exact ⟨ih₁ hnb.1, ih₂ hnb.2⟩
  | exD y φ ih =>
    simp only [isBound_exD, not_or] at hnb
    exact Or.inr ⟨Or.inr (Ne.symm hnb.1), ih hnb.2⟩
  | exD2 Y φ ih => exact ih hnb

/-- Lemma `L23` (`MSOinHOL_deep_subst_lemma.thy`): every variable is substitutable for itself in
any formula. -/
theorem substitutable_self (φ : Formula) (x : FoVar) :
    substitutable φ x x := by
  induction φ with
  | atmD | prdD => trivial
  | negD φ ih => exact ih
  | andD φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | exD y φ ih =>
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ⟨Or.inr hyx, ih⟩
  | exD2 Y φ ih => exact ih

/-- First-order `SubstitutionLemma` (`MSOinHOL_deep_subst_lemma.thy`): if $z$ is substitutable for
$x$ in $\varphi$, evaluating $[x \leftarrow z](\varphi)$ under assignment $g$ is equivalent to
evaluating $\varphi$ under $g[x \leftarrow g(z)]$. -/
theorem substitutionLemma {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) (x z : FoVar)
    (hsub : substitutable φ x z) :
    RelativeTruthD I domD domE g G (subst φ x z) ↔
      RelativeTruthD I domD domE (foUpdate g x (g z)) G φ := by
  induction φ generalizing g G with
  | atmD r u v =>
    dsimp only [subst]
    simp only [relativeTruthD_atmD, foUpdate_apply]
    rcases eq_or_ne x u with rfl | hux <;> rcases eq_or_ne x v with rfl | hvx
    · simp
    · simp [hvx, hvx.symm]
    · simp [hux, hux.symm]
    · simp [hux, hux.symm, hvx, hvx.symm]
  | prdD X w =>
    dsimp only [subst]
    simp only [relativeTruthD_prdD, foUpdate_apply]
    rcases eq_or_ne x w with rfl | hwx
    · simp
    · simp [hwx, hwx.symm]
  | negD φ ih => exact not_congr (ih g G hsub)
  | andD φ ψ ih₁ ih₂ => exact and_congr (ih₁ g G hsub.1) (ih₂ g G hsub.2)
  | exD y φ ih =>
    dsimp [subst]
    split_ifs with hxy
    · subst hxy
      simp only [relativeTruthD_exD]
      exact exists_congr (fun d ↦ and_congr_right (fun _ ↦ by rw [foUpdate_idem]))
    · rcases hsub with rfl | ⟨hcond, hsub'⟩
      · exact False.elim (hxy rfl)
      · simp only [relativeTruthD_exD]
        apply exists_congr; intro d; apply and_congr_right; intro _
        rcases hcond with hnotfree | hyz
        · rw [subst_of_not_isFree z hnotfree, foUpdate_comm g (g z) d hxy]
          exact (fo_irrelevance I domD domE (foUpdate g y d) G (g z) hnotfree).symm
        · rw [ih (foUpdate g y d) G hsub', foUpdate_of_ne g d (Ne.symm hyz),
            foUpdate_comm g d (g z) (Ne.symm hxy)]
  | exD2 Y φ ih =>
    simp only [subst, relativeTruthD_exD2]
    exact exists_congr (fun S ↦ and_congr_right (fun _ ↦ ih g (soUpdate G Y S) hsub))

/-- Explicit single-binder rename evaluation `rename_eval` (`MSOinHOL_subst_extras.thy`): if
`fresh φ ≤ f` and `y < f`, then evaluating $[y \leftarrow f](\varphi)$ under $g[f \leftarrow d]$
is equivalent to evaluating $\varphi$ under $g[y \leftarrow d]$. -/
theorem rename_eval {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) {y f : FoVar} (d : D)
    (hfr : fresh φ ≤ f) (hyf : y < f) :
    RelativeTruthD I domD domE (foUpdate g f d) G (subst φ y f) ↔
      RelativeTruthD I domD domE (foUpdate g y d) G φ := by
  have hnotIn : notIn f φ := notIn_of_fresh_le hfr
  have hsub : substitutable φ y f := substitutable_of_notIn y hnotIn
  have hfy : f ≠ y := ne_of_gt hyf
  rw [substitutionLemma I domD domE (foUpdate g f d) G φ y f hsub, foUpdate_same,
    foUpdate_comm g d d hfy]
  exact fo_irrelevance I domD domE (foUpdate g y d) G d hnotIn.1

/-! ## 4. Alphabetic renaming and capture-avoiding safe substitution
(`L17`, `L20`--`L22`, `L27`--`L29`) -/

/-- First-order alphabetic renaming `ren_for_subst` (`MSOinHOL_deep_subst_lemma.thy`): renames
bound occurrences of $z$ that would capture a free $x$ to `max (fresh φ) (z + 1)`. -/
def renForSubst (x z : FoVar) : Formula → Formula
  | .atmD r u v => .atmD r u v
  | .prdD X w => .prdD X w
  | .negD φ => .negD (renForSubst x z φ)
  | .andD φ ψ => .andD (renForSubst x z φ) (renForSubst x z ψ)
  | .exD y φ =>
    if y = z ∧ isFree x φ then
      let f := max (fresh φ) (z + 1)
      let φ' := subst φ y f
      .exD f (renForSubst x z φ')
    else
      .exD y (renForSubst x z φ)
  | .exD2 Y φ => .exD2 Y (renForSubst x z φ)
termination_by φ => φ.size
decreasing_by
  all_goals
    simp only [Formula.size_negD, Formula.size_andD, Formula.size_exD, Formula.size_exD2,
      size_subst]
    omega

@[simp, grind =]
theorem renForSubst_atmD (x z : FoVar) (r : RelSym) (u v : FoVar) :
    renForSubst x z (.atmD r u v) = .atmD r u v := by
  rw [renForSubst]

@[simp, grind =]
theorem renForSubst_prdD (x z : FoVar) (X : SoVar) (w : FoVar) :
    renForSubst x z (.prdD X w) = .prdD X w := by
  rw [renForSubst]

@[simp, grind =]
theorem renForSubst_negD (x z : FoVar) (φ : Formula) :
    renForSubst x z (.negD φ) = .negD (renForSubst x z φ) := by
  rw [renForSubst]

@[simp, grind =]
theorem renForSubst_andD (x z : FoVar) (φ ψ : Formula) :
    renForSubst x z (.andD φ ψ) = .andD (renForSubst x z φ) (renForSubst x z ψ) := by
  rw [renForSubst]

theorem renForSubst_exD (x z y : FoVar) (φ : Formula) :
    renForSubst x z (.exD y φ) =
      if y = z ∧ isFree x φ then
        let f := max (fresh φ) (z + 1)
        .exD f (renForSubst x z (subst φ y f))
      else
        .exD y (renForSubst x z φ) := by
  rw [renForSubst]

@[simp, grind =]
theorem renForSubst_exD2 (x z : FoVar) (Y : SoVar) (φ : Formula) :
    renForSubst x z (.exD2 Y φ) = .exD2 Y (renForSubst x z φ) := by
  rw [renForSubst]

/-- Lemma `L17` (`MSOinHOL_deep_subst_lemma.thy`): alphabetic renaming preserves formula size. -/
@[simp, grind =]
theorem size_renForSubst (x z : FoVar) (φ : Formula) :
    (renForSubst x z φ).size = φ.size := by
  refine Formula.qInduct
    (P := fun φ ↦ ∀ x z, (renForSubst x z φ).size = φ.size)
    (fun r u v x z ↦ by simp)
    (fun X w x z ↦ by simp)
    (fun ψ ih x z ↦ by simp [ih])
    (fun ψ₁ ψ₂ ih₁ ih₂ x z ↦ by simp [ih₁, ih₂])
    (fun y ψ ih x z ↦ ?_)
    (fun Y ψ ih x z ↦ by simp [ih ψ le_rfl])
    φ x z
  rw [renForSubst_exD]
  split_ifs with h
  · dsimp only
    rw [Formula.size_exD, ih (subst ψ y (max (fresh ψ) (z + 1))) (by simp), size_subst,
      Formula.size_exD]
  · rw [Formula.size_exD, ih ψ le_rfl, Formula.size_exD]

/-- Lemma `L20` (`MSOinHOL_deep_subst_lemma.thy`): alphabetic renaming for $x \leftarrow z$
preserves freeness of $x$. -/
@[simp, grind =]
theorem isFree_renForSubst (x z : FoVar) (φ : Formula) :
    isFree x (renForSubst x z φ) ↔ isFree x φ := by
  refine Formula.qInduct
    (P := fun φ ↦ isFree x (renForSubst x z φ) ↔ isFree x φ)
    (fun r u v ↦ by simp)
    (fun X w ↦ by simp)
    (fun ψ ih ↦ by simp [ih])
    (fun ψ₁ ψ₂ ih₁ ih₂ ↦ by simp [ih₁, ih₂])
    (fun y ψ ih ↦ ?_)
    (fun Y ψ ih ↦ by simp [ih ψ le_rfl])
    φ
  rw [renForSubst_exD]
  split_ifs with h
  · rcases h with ⟨rfl, hfree⟩
    set f := max (fresh ψ) (y + 1)
    have hlt : x < f := lt_of_lt_of_le (lt_fresh_of_isFree hfree) (le_max_left _ _)
    have hxf : x ≠ f := ne_of_lt hlt
    have hyf : y ≠ f := ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self y) (le_max_right _ _))
    simp only [isFree_exD, ih (subst ψ y f) (by simp)]
    by_cases hxy : x = y
    · subst hxy
      simp [not_isFree_subst_of_ne ψ hyf]
    · simp [hxf, hxy, hfree, isFree_subst_of_ne_left f hfree (Ne.symm hxy)]
  · simp [ih ψ le_rfl]

/-- Lemma `L21` (`MSOinHOL_deep_subst_lemma.thy`): alphabetic renaming preserves relative truth. -/
theorem renForSubst_eval {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (x z : FoVar) (φ : Formula) :
    RelativeTruthD I domD domE g G (renForSubst x z φ) ↔
      RelativeTruthD I domD domE g G φ := by
  refine Formula.qInduct
    (P := fun φ ↦ ∀ g G, RelativeTruthD I domD domE g G (renForSubst x z φ) ↔
      RelativeTruthD I domD domE g G φ)
    (fun r u v g G ↦ by simp)
    (fun X w g G ↦ by simp)
    (fun ψ ih g G ↦ by simp [ih g G])
    (fun ψ₁ ψ₂ ih₁ ih₂ g G ↦ by simp [ih₁ g G, ih₂ g G])
    (fun y ψ ih g G ↦ ?_)
    (fun Y ψ ih g G ↦ ?_)
    φ g G
  · rw [renForSubst_exD]
    split_ifs with h
    · rcases h with ⟨rfl, _⟩
      set f := max (fresh ψ) (y + 1)
      simp only [relativeTruthD_exD]
      apply exists_congr; intro d; apply and_congr_right; intro _
      rw [ih (subst ψ y f) (by simp) (foUpdate g f d) G]
      exact rename_eval I domD domE g G ψ d (le_max_left _ _)
        (lt_of_lt_of_le (Nat.lt_succ_self y) (le_max_right _ _))
    · simp only [relativeTruthD_exD]
      exact exists_congr (fun d ↦ and_congr_right (fun _ ↦ ih ψ le_rfl (foUpdate g y d) G))
  · simp only [renForSubst_exD2, relativeTruthD_exD2]
    exact exists_congr (fun S ↦ and_congr_right (fun _ ↦ ih ψ le_rfl g (soUpdate G Y S)))

/-- Lemma `L22` (`MSOinHOL_deep_subst_lemma.thy`): `renForSubst x z φ` makes $z$ unconditionally
substitutable for $x$. -/
theorem substitutable_renForSubst (x z : FoVar) (φ : Formula) :
    substitutable (renForSubst x z φ) x z := by
  refine Formula.qInduct
    (P := fun φ ↦ substitutable (renForSubst x z φ) x z)
    (fun _ _ _ ↦ by simp [substitutable])
    (fun _ _ ↦ by simp [substitutable])
    (fun _ ih ↦ by simp [substitutable, ih])
    (fun _ _ ih₁ ih₂ ↦ by simp [substitutable, ih₁, ih₂])
    (fun y ψ ih ↦ ?_)
    (fun _ ψ ih ↦ by simp [substitutable, ih ψ le_rfl])
    φ
  rw [renForSubst_exD]
  split_ifs with h
  · rcases h with ⟨rfl, _⟩
    set f := max (fresh ψ) (y + 1)
    have hfy : f ≠ y := ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self y) (le_max_right _ _))
    exact Or.inr ⟨Or.inr hfy, ih (subst ψ y f) (by simp)⟩
  · refine Or.inr ⟨?_, ih ψ le_rfl⟩
    by_cases hyz : y = z
    · left
      rw [isFree_renForSubst]
      exact fun hfree ↦ h ⟨hyz, hfree⟩
    · exact Or.inr hyz

/-- Capture-avoiding first-order safe substitution $[x \leftarrow_r z](\varphi)$ (`ren_subst`),
defined by composing alphabetic renaming `renForSubst` with `subst`. -/
def renSubst (φ : Formula) (x z : FoVar) : Formula :=
  subst (renForSubst x z φ) x z

theorem renSubst_def (φ : Formula) (x z : FoVar) :
    renSubst φ x z = subst (renForSubst x z φ) x z := rfl

/-- Lemma `L28` (`MSOinHOL_deep_subst_lemma.thy`): safe substitution preserves formula size. -/
@[simp, grind =]
theorem size_renSubst (φ : Formula) (x z : FoVar) :
    (renSubst φ x z).size = φ.size := by
  simp [renSubst]

@[simp, grind =]
theorem renSubst_atmD (r : RelSym) (u v x z : FoVar) :
    renSubst (.atmD r u v) x z =
      .atmD r (if x = u then z else u) (if x = v then z else v) := by
  simp [renSubst, subst]

@[simp, grind =]
theorem renSubst_prdD (X : SoVar) (w x z : FoVar) :
    renSubst (.prdD X w) x z = .prdD X (if x = w then z else w) := by
  simp [renSubst, subst]

@[simp, grind =]
theorem renSubst_negD (φ : Formula) (x z : FoVar) :
    renSubst (.negD φ) x z = .negD (renSubst φ x z) := by
  simp [renSubst, subst]

@[simp, grind =]
theorem renSubst_andD (φ ψ : Formula) (x z : FoVar) :
    renSubst (.andD φ ψ) x z = .andD (renSubst φ x z) (renSubst ψ x z) := by
  simp [renSubst, subst]

@[simp, grind =]
theorem renSubst_orD (φ ψ : Formula) (x z : FoVar) :
    renSubst (Formula.orD φ ψ) x z = Formula.orD (renSubst φ x z) (renSubst ψ x z) := by
  simp [Formula.orD_def]

@[simp, grind =]
theorem renSubst_impD (φ ψ : Formula) (x z : FoVar) :
    renSubst (Formula.impD φ ψ) x z = Formula.impD (renSubst φ x z) (renSubst ψ x z) := by
  simp [Formula.impD_def]

@[simp, grind =]
theorem renSubst_iffD (φ ψ : Formula) (x z : FoVar) :
    renSubst (Formula.iffD φ ψ) x z = Formula.iffD (renSubst φ x z) (renSubst ψ x z) := by
  simp [Formula.iffD_def]

@[simp, grind =]
theorem renSubst_exD2 (Y : SoVar) (φ : Formula) (x z : FoVar) :
    renSubst (.exD2 Y φ) x z = .exD2 Y (renSubst φ x z) := by
  simp [renSubst, subst]

@[simp, grind =]
theorem renSubst_allD2 (Y : SoVar) (φ : Formula) (x z : FoVar) :
    renSubst (Formula.allD2 Y φ) x z = Formula.allD2 Y (renSubst φ x z) := by
  simp [Formula.allD2_def]

/-- Safe-substitution evaluation lemma `L27` (`MSOinHOL_deep_subst_lemma.thy`): capture-avoiding
first-order substitution $[x \leftarrow_r z](\varphi)$ unconditionally commutes with assignment
update $g[x \leftarrow g(z)]$. -/
@[simp, grind =]
theorem renSubst_eval {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) (x z : FoVar) :
    RelativeTruthD I domD domE g G (renSubst φ x z) ↔
      RelativeTruthD I domD domE (foUpdate g x (g z)) G φ := by
  rw [renSubst_def,
    substitutionLemma I domD domE g G (renForSubst x z φ) x z (substitutable_renForSubst x z φ)]
  exact renForSubst_eval I domD domE (foUpdate g x (g z)) G x z φ

/-- Surjective-range first-order existential equation `L29` (`MSOinHOL_deep_subst_lemma.thy`):
when $g$ surjects onto `domD` (`OntoPred g domD`), a deep first-order existential
$\exists^d x.\,\varphi$ is equivalent to an existential over variable symbols $z \in V$ via safe
substitution. -/
theorem exD_onto_iff {D : Type u} (I : Interp D) {domD : FoDom D} (domE : SoDom D)
    {g : FoAssign D} (G : SoAssign D) (x : FoVar) (φ : Formula) (hg : OntoPred g domD) :
    RelativeTruthD I domD domE g G (.exD x φ) ↔
      ∃ z : FoVar, RelativeTruthD I domD domE g G (renSubst φ x z) := by
  rw [hg]
  simp only [relativeTruthD_exD, rangePred_apply, renSubst_eval]
  exact ⟨fun ⟨_, ⟨z, rfl⟩, hφ⟩ ↦ ⟨z, hφ⟩, fun ⟨z, hφ⟩ ↦ ⟨g z, ⟨z, rfl⟩, hφ⟩⟩

/-- Range-domain specialization of `L29`. -/
theorem exD_range_iff {D : Type u} (I : Interp D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (x : FoVar) (φ : Formula) :
    RelativeTruthD I (RangePred g) domE g G (.exD x φ) ↔
      ∃ z : FoVar, RelativeTruthD I (RangePred g) domE g G (renSubst φ x z) :=
  exD_onto_iff I domE G x φ (ontoPred_rangePred g)

end Papers.arxiv_2609_07345
end
