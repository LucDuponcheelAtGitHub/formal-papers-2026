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

public import Papers.arxiv_2609_07345.SubstitutionFO

/-!
# Second-Order Substitution Machinery and Two-Sorted Coincidence

This module formalizes Part B (second-order monadic variable machinery) of
`MSOinHOL_deep_subst_lemma.thy`, `rename_eval2` from `MSOinHOL_subst_extras.thy`, the derived
second-order quantifier rewrite lemmas from `MSOinHOL_experiments_classic_elementary.thy`, and the
two-sorted coincidence lemma `coincidence` from `MSOinHOL_lowenheim_skolem_lemmas.thy` in
`arXiv:2609.07345v3`.

## Main declarations

- `Papers.arxiv_2609_07345.isFree2`, `Papers.arxiv_2609_07345.isBound2`,
  `Papers.arxiv_2609_07345.notIn2`, `Papers.arxiv_2609_07345.fresh2`: second-order occurrence
  predicates and fresh-variable bound function with companion lemmas `N5`--`N11`.
- `Papers.arxiv_2609_07345.so_irrelevance` (`N12`): second-order irrelevance lemma.
- `Papers.arxiv_2609_07345.subst2` (`Subst2`), `Papers.arxiv_2609_07345.substitutable2`
  (`SubstitutableForIn2`), `Papers.arxiv_2609_07345.substitutionLemma2` (`SubstitutionLemma2`),
  and `Papers.arxiv_2609_07345.rename_eval2`: variable-for-variable second-order substitution
  and single-binder renaming (`N13`--`N14`, `N16`, `N18`--`N19`).
- `Papers.arxiv_2609_07345.renForSubst2` (`ren_for_subst2`),
  `Papers.arxiv_2609_07345.renSubst2` (`ren_subst2`): second-order alphabetic renaming and
  capture-avoiding safe substitution with `N17`, `N20`--`N22`, `N27` (`renSubst2_eval`),
  `N28` (`size_renSubst2`), and `N29` (`exD2_onto_iff`).
- `Papers.arxiv_2609_07345.renForSubst2_allD2` (`ren_for_subst2_simp_All`),
  `Papers.arxiv_2609_07345.subst2_allD2` (`subst2_all`),
  `Papers.arxiv_2609_07345.isFree2_iffD` (`free2_in_equiv`),
  `Papers.arxiv_2609_07345.isFree2_allD` (`free2_in_all`),
  `Papers.arxiv_2609_07345.isFree2_allD2` (`free2_in_all2`): derived quantifier rewrite rules.
- `Papers.arxiv_2609_07345.coincidence`: two-sorted coincidence lemma generalizing `L12` and
  `N12`.

## Source correspondence

- `sec:subst`, `fig:MSOinHOL_deep_subst_lemma.thy.2`--`3`
  (`MSOinHOL_paper.tex:440-485, 1053-1061`): Part B second-order substitution apparatus.
- `fig:MSOinHOL_subst_extras.thy` (`MSOinHOL_paper.tex:1063-1065`): `rename_eval2`.
- `fig:MSOinHOL_experiments_classic_elementary.thy.1` (`MSOinHOL_paper.tex:1155-1159`):
  `ren_for_subst2_simp_All`, `subst2_all`, `free2_in_equiv`, `free2_in_all`, `free2_in_all2`.
- `app:proof`, `fig:MSOinHOL_lowenheim_skolem_lemmas.thy.1` (`MSOinHOL_paper.tex:942-949, 1089`):
  two-sorted coincidence lemma `coincidence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

/-! ## 1. Second-order occurrences, freshness, and irrelevance (`N5`--`N12`) -/

/-- Second-order free variable predicate `is_free2`: `isFree2 X φ` holds iff monadic predicate
variable $X$ occurs free in $\varphi$. The first-order binder `exD` is transparent. -/
def isFree2 (X : SoVar) : Formula → Prop
  | .atmD _ _ _ => False
  | .prdD Y _ => X = Y
  | .negD φ => isFree2 X φ
  | .andD φ ψ => isFree2 X φ ∨ isFree2 X ψ
  | .exD _ φ => isFree2 X φ
  | .exD2 Y φ => isFree2 X φ ∧ X ≠ Y

@[simp, grind =]
theorem isFree2_atmD (X : SoVar) (r : RelSym) (u v : FoVar) :
    isFree2 X (.atmD r u v) ↔ False := Iff.rfl

@[simp, grind =]
theorem isFree2_prdD (X Y : SoVar) (u : FoVar) :
    isFree2 X (.prdD Y u) ↔ X = Y := Iff.rfl

@[simp, grind =]
theorem isFree2_negD (X : SoVar) (φ : Formula) :
    isFree2 X (.negD φ) ↔ isFree2 X φ := Iff.rfl

@[simp, grind =]
theorem isFree2_andD (X : SoVar) (φ ψ : Formula) :
    isFree2 X (.andD φ ψ) ↔ isFree2 X φ ∨ isFree2 X ψ := Iff.rfl

@[simp, grind =]
theorem isFree2_exD (X : SoVar) (y : FoVar) (φ : Formula) :
    isFree2 X (.exD y φ) ↔ isFree2 X φ := Iff.rfl

@[simp, grind =]
theorem isFree2_exD2 (X Y : SoVar) (φ : Formula) :
    isFree2 X (.exD2 Y φ) ↔ isFree2 X φ ∧ X ≠ Y := Iff.rfl

@[simp, grind =]
theorem isFree2_orD (X : SoVar) (φ ψ : Formula) :
    isFree2 X (Formula.orD φ ψ) ↔ isFree2 X φ ∨ isFree2 X ψ := Iff.rfl

@[simp, grind =]
theorem isFree2_impD (X : SoVar) (φ ψ : Formula) :
    isFree2 X (Formula.impD φ ψ) ↔ isFree2 X φ ∨ isFree2 X ψ := Iff.rfl

/-- Simplification rule `free2_in_equiv` (`MSOinHOL_experiments_classic_elementary.thy`):
second-order free variables of a biconditional. -/
@[simp, grind =]
theorem isFree2_iffD (X : SoVar) (φ ψ : Formula) :
    isFree2 X (Formula.iffD φ ψ) ↔ isFree2 X φ ∨ isFree2 X ψ := by
  simp [Formula.iffD_def]; tauto

/-- Simplification rule `free2_in_all` (`MSOinHOL_experiments_classic_elementary.thy`):
second-order free variables pass transparently through first-order universal quantification. -/
@[simp, grind =]
theorem isFree2_allD (X : SoVar) (y : FoVar) (φ : Formula) :
    isFree2 X (Formula.allD y φ) ↔ isFree2 X φ := Iff.rfl

/-- Simplification rule `free2_in_all2` (`MSOinHOL_experiments_classic_elementary.thy`):
second-order free variables of a second-order universal quantifier. -/
@[simp, grind =]
theorem isFree2_allD2 (X Y : SoVar) (φ : Formula) :
    isFree2 X (Formula.allD2 Y φ) ↔ isFree2 X φ ∧ X ≠ Y := Iff.rfl

/-- Decidability of second-order free variable occurrences. -/
instance instDecidableIsFree2 (X : SoVar) : (φ : Formula) → Decidable (isFree2 X φ)
  | .atmD _ _ _ => inferInstanceAs (Decidable False)
  | .prdD Y _ => inferInstanceAs (Decidable (X = Y))
  | .negD φ => instDecidableIsFree2 X φ
  | .andD φ ψ =>
    @instDecidableOr _ _ (instDecidableIsFree2 X φ) (instDecidableIsFree2 X ψ)
  | .exD _ φ => instDecidableIsFree2 X φ
  | .exD2 Y φ =>
    @instDecidableAnd _ _ (instDecidableIsFree2 X φ) (inferInstanceAs (Decidable (X ≠ Y)))

/-- Second-order bound variable predicate `is_bound2`: `isBound2 X φ` holds iff monadic predicate
variable $X$ occurs bound by some `exD2` binder in $\varphi$. -/
def isBound2 (X : SoVar) : Formula → Prop
  | .atmD _ _ _ => False
  | .prdD _ _ => False
  | .negD φ => isBound2 X φ
  | .andD φ ψ => isBound2 X φ ∨ isBound2 X ψ
  | .exD _ φ => isBound2 X φ
  | .exD2 Y φ => X = Y ∨ isBound2 X φ

@[simp, grind =]
theorem isBound2_atmD (X : SoVar) (r : RelSym) (u v : FoVar) :
    isBound2 X (.atmD r u v) ↔ False := Iff.rfl

@[simp, grind =]
theorem isBound2_prdD (X Y : SoVar) (u : FoVar) :
    isBound2 X (.prdD Y u) ↔ False := Iff.rfl

@[simp, grind =]
theorem isBound2_negD (X : SoVar) (φ : Formula) :
    isBound2 X (.negD φ) ↔ isBound2 X φ := Iff.rfl

@[simp, grind =]
theorem isBound2_andD (X : SoVar) (φ ψ : Formula) :
    isBound2 X (.andD φ ψ) ↔ isBound2 X φ ∨ isBound2 X ψ := Iff.rfl

@[simp, grind =]
theorem isBound2_exD (X : SoVar) (y : FoVar) (φ : Formula) :
    isBound2 X (.exD y φ) ↔ isBound2 X φ := Iff.rfl

@[simp, grind =]
theorem isBound2_exD2 (X Y : SoVar) (φ : Formula) :
    isBound2 X (.exD2 Y φ) ↔ X = Y ∨ isBound2 X φ := Iff.rfl

/-- Second-order non-occurrence predicate `not2_in`: $X$ is neither free nor bound in $\varphi$. -/
def notIn2 (X : SoVar) (φ : Formula) : Prop :=
  ¬ isFree2 X φ ∧ ¬ isBound2 X φ

theorem notIn2_def (X : SoVar) (φ : Formula) :
    notIn2 X φ = (¬ isFree2 X φ ∧ ¬ isBound2 X φ) := rfl

@[simp, grind =]
theorem notIn2_iff (X : SoVar) (φ : Formula) :
    notIn2 X φ ↔ ¬ isFree2 X φ ∧ ¬ isBound2 X φ := Iff.rfl

/-- Fresh second-order variable bound `fresh2` (`MSOinHOL_deep_subst_lemma.thy`): strictly larger
than every second-order variable occurring (free or bound) in $\varphi$. -/
def fresh2 : Formula → ℕ
  | .atmD _ _ _ => 0
  | .prdD Y _ => Y + 1
  | .negD φ => fresh2 φ
  | .andD φ ψ => max (fresh2 φ) (fresh2 ψ)
  | .exD _ φ => fresh2 φ
  | .exD2 Y φ => max (Y + 1) (fresh2 φ)

@[simp, grind =]
theorem fresh2_atmD (r : RelSym) (u v : FoVar) :
    fresh2 (.atmD r u v) = 0 := rfl

@[simp, grind =]
theorem fresh2_prdD (Y : SoVar) (z : FoVar) :
    fresh2 (.prdD Y z) = Y + 1 := rfl

@[simp, grind =]
theorem fresh2_negD (φ : Formula) :
    fresh2 (.negD φ) = fresh2 φ := rfl

@[simp, grind =]
theorem fresh2_andD (φ ψ : Formula) :
    fresh2 (.andD φ ψ) = max (fresh2 φ) (fresh2 ψ) := rfl

@[simp, grind =]
theorem fresh2_exD (y : FoVar) (φ : Formula) :
    fresh2 (.exD y φ) = fresh2 φ := rfl

@[simp, grind =]
theorem fresh2_exD2 (Y : SoVar) (φ : Formula) :
    fresh2 (.exD2 Y φ) = max (Y + 1) (fresh2 φ) := rfl

/-- Lemma `N5` (`MSOinHOL_deep_subst_lemma.thy`): every bound second-order variable of $\varphi$ is
strictly smaller than `fresh2 φ`. -/
theorem lt_fresh2_of_isBound2 {X : SoVar} {φ : Formula} (h : isBound2 X φ) :
    X < fresh2 φ := by
  induction φ with
  | atmD | prdD => cases h
  | negD φ ih => exact ih h
  | andD φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ih₁ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₂ h) (le_max_right _ _)
  | exD y φ ih => exact ih h
  | exD2 Y φ ih =>
    rcases h with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self X) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih h) (le_max_right _ _)

/-- Lemma `N6` (`MSOinHOL_deep_subst_lemma.thy`): every free second-order variable of $\varphi$ is
strictly smaller than `fresh2 φ`. -/
theorem lt_fresh2_of_isFree2 {X : SoVar} {φ : Formula} (h : isFree2 X φ) :
    X < fresh2 φ := by
  induction φ with
  | atmD => cases h
  | prdD Y u => subst h; exact Nat.lt_succ_self X
  | negD φ ih => exact ih h
  | andD φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ih₁ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₂ h) (le_max_right _ _)
  | exD y φ ih => exact ih h
  | exD2 Y φ ih => exact lt_of_lt_of_le (ih h.1) (le_max_right _ _)

/-- Any second-order variable $F \ge \mathrm{fresh2}\,\varphi$ does not occur in $\varphi$. -/
theorem notIn2_of_fresh2_le {φ : Formula} {F : SoVar} (hF : fresh2 φ ≤ F) :
    notIn2 F φ :=
  ⟨fun h ↦ Nat.not_lt_of_ge hF (lt_fresh2_of_isFree2 h),
   fun h ↦ Nat.not_lt_of_ge hF (lt_fresh2_of_isBound2 h)⟩

/-- Lemma `N7` (`MSOinHOL_deep_subst_lemma.thy`): `fresh2 φ` does not occur in $\varphi$. -/
theorem fresh2_notIn2 (φ : Formula) :
    notIn2 (fresh2 φ) φ :=
  notIn2_of_fresh2_le le_rfl

/-- Lemma `N8` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh2 φ) (fresh2 ψ)` is not free in
$\varphi$. -/
theorem max_fresh2_not_isFree2_left (φ ψ : Formula) :
    ¬ isFree2 (max (fresh2 φ) (fresh2 ψ)) φ :=
  (notIn2_of_fresh2_le (le_max_left (fresh2 φ) (fresh2 ψ))).1

/-- Lemma `N9` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh2 φ) (fresh2 ψ)` is not bound in
$\varphi$. -/
theorem max_fresh2_not_isBound2_left (φ ψ : Formula) :
    ¬ isBound2 (max (fresh2 φ) (fresh2 ψ)) φ :=
  (notIn2_of_fresh2_le (le_max_left (fresh2 φ) (fresh2 ψ))).2

/-- Lemma `N10` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh2 φ) (fresh2 ψ)` is not free in
$\psi$. -/
theorem max_fresh2_not_isFree2_right (φ ψ : Formula) :
    ¬ isFree2 (max (fresh2 φ) (fresh2 ψ)) ψ :=
  (notIn2_of_fresh2_le (le_max_right (fresh2 φ) (fresh2 ψ))).1

/-- Lemma `N11` (`MSOinHOL_deep_subst_lemma.thy`): `max (fresh2 φ) (fresh2 ψ)` is not bound in
$\psi$. -/
theorem max_fresh2_not_isBound2_right (φ ψ : Formula) :
    ¬ isBound2 (max (fresh2 φ) (fresh2 ψ)) ψ :=
  (notIn2_of_fresh2_le (le_max_right (fresh2 φ) (fresh2 ψ))).2

/-- Finite set of free second-order variables of a formula $\varphi$. -/
def freeSoVars : Formula → Finset SoVar
  | .atmD _ _ _ => ∅
  | .prdD Y _ => {Y}
  | .negD φ => freeSoVars φ
  | .andD φ ψ => freeSoVars φ ∪ freeSoVars ψ
  | .exD _ φ => freeSoVars φ
  | .exD2 Y φ => (freeSoVars φ).erase Y

@[simp, grind =]
theorem mem_freeSoVars {X : SoVar} {φ : Formula} :
    X ∈ freeSoVars φ ↔ isFree2 X φ := by
  induction φ with
  | atmD r u v => simp [freeSoVars]
  | prdD Y u => simp [freeSoVars]
  | negD φ ih => simpa [freeSoVars] using ih
  | andD φ ψ ih₁ ih₂ => simp [freeSoVars, ih₁, ih₂]
  | exD y φ ih => simpa [freeSoVars] using ih
  | exD2 Y φ ih => simp [freeSoVars, ih, and_comm]

/-- Second-order irrelevance lemma `N12` (`MSOinHOL_deep_subst_lemma.thy`): updating a
second-order assignment at a variable $Y$ not free in $\varphi$ does not affect truth. -/
theorem so_irrelevance {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {X : SoVar} (S : D → Prop) {φ : Formula}
    (h : ¬ isFree2 X φ) :
    RelativeTruthD I domD domE g (soUpdate G X S) φ ↔ RelativeTruthD I domD domE g G φ := by
  induction φ generalizing g G with
  | atmD r u v => rfl
  | prdD Y u =>
    simp only [isFree2_prdD] at h
    simp [Ne.symm h]
  | negD φ ih => exact not_congr (ih g G h)
  | andD φ ψ ih₁ ih₂ =>
    simp only [isFree2_andD, not_or] at h
    exact and_congr (ih₁ g G h.1) (ih₂ g G h.2)
  | exD y φ ih =>
    simp only [isFree2_exD] at h
    exact exists_congr (fun d ↦ and_congr_right (fun _ ↦ ih (foUpdate g y d) G h))
  | exD2 Y φ ih =>
    simp only [isFree2_exD2, not_and_or] at h
    apply exists_congr; intro T; apply and_congr_right; intro _
    rcases Decidable.em (X = Y) with rfl | hXY
    · simp
    · have hfree : ¬ isFree2 X φ := h.resolve_right (not_not.mpr hXY)
      rw [soUpdate_comm G S T hXY]
      exact ih g (soUpdate G Y T) hfree

/-! ## 2. Second-order substitution, substitutability, and `rename_eval2` (`N13`--`N19`) -/

/-- Variable-for-variable second-order substitution $[X \leftarrow_2 Z](\varphi)$ (`Subst2`),
replacing free occurrences of monadic predicate variable $X$ by $Z$. -/
def subst2 : Formula → SoVar → SoVar → Formula
  | .atmD r u v, _, _ => .atmD r u v
  | .prdD Y w, X, Z => .prdD (if X = Y then Z else Y) w
  | .negD φ, X, Z => .negD (subst2 φ X Z)
  | .andD φ ψ, X, Z => .andD (subst2 φ X Z) (subst2 ψ X Z)
  | .exD y φ, X, Z => .exD y (subst2 φ X Z)
  | .exD2 Y φ, X, Z => if X = Y then .exD2 Y φ else .exD2 Y (subst2 φ X Z)

/-- Lemma `N13` (`MSOinHOL_deep_subst_lemma.thy`): second-order substitution preserves formula
size. -/
@[simp, grind =]
theorem size_subst2 (φ : Formula) (X Z : SoVar) :
    (subst2 φ X Z).size = φ.size := by
  induction φ with
  | atmD | prdD => rfl
  | negD φ ih => simp [subst2, ih]
  | andD φ ψ ih₁ ih₂ => simp [subst2, ih₁, ih₂]
  | exD y φ ih => simp [subst2, ih]
  | exD2 Y φ ih => dsimp [subst2]; split_ifs <;> simp [ih]

/-- Lemma `N14` (`MSOinHOL_deep_subst_lemma.thy`): substituting a second-order variable for itself
is the identity. -/
@[simp, grind =]
theorem subst2_self (φ : Formula) (X : SoVar) :
    subst2 φ X X = φ := by
  induction φ with
  | atmD => rfl
  | prdD Y w => dsimp [subst2]; congr 1; split_ifs <;> subst_vars <;> rfl
  | negD φ ih => simp [subst2, ih]
  | andD φ ψ ih₁ ih₂ => simp [subst2, ih₁, ih₂]
  | exD y φ ih => simp [subst2, ih]
  | exD2 Y φ ih => dsimp [subst2]; split_ifs <;> simp [ih]

/-- Lemma `N16` (`MSOinHOL_deep_subst_lemma.thy`): if $A \neq X$, then $A$ does not occur free in
$[A \leftarrow_2 X](\varphi)$. -/
theorem not_isFree2_subst2_of_ne (φ : Formula) {A X : SoVar} (h : A ≠ X) :
    ¬ isFree2 A (subst2 φ A X) := by
  induction φ with
  | atmD => simp [subst2]
  | prdD Y w =>
    dsimp [subst2]
    simp only [isFree2_prdD]
    split_ifs <;> simp_all
  | negD φ ih => exact ih
  | andD φ ψ ih₁ ih₂ => simp [subst2, ih₁, ih₂]
  | exD y φ ih => exact ih
  | exD2 Y φ ih =>
    dsimp [subst2]
    split_ifs with hAY
    · subst hAY; simp
    · simp [ih]

/-- Lemma `N19` (`MSOinHOL_deep_subst_lemma.thy`): substituting $Y \neq X$ preserves freeness of
$X$. -/
theorem isFree2_subst2_of_ne_left {X Y : SoVar} (Z : SoVar) {ψ : Formula}
    (hX : isFree2 X ψ) (hYX : Y ≠ X) :
    isFree2 X (subst2 ψ Y Z) := by
  induction ψ with
  | atmD => cases hX
  | prdD W w =>
    dsimp [subst2]
    subst hX; simp [hYX]
  | negD φ ih => exact ih hX
  | andD φ₁ φ₂ ih₁ ih₂ =>
    rcases hX with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | exD y φ ih => exact ih hX
  | exD2 W φ ih =>
    dsimp [subst2]
    split_ifs with hYW
    · exact hX
    · exact ⟨ih hX.1, hX.2⟩

/-- Substituting for a non-free second-order variable leaves a formula unchanged. -/
theorem subst2_of_not_isFree2 {φ : Formula} {X : SoVar} (Z : SoVar) (h : ¬ isFree2 X φ) :
    subst2 φ X Z = φ := by
  induction φ with
  | atmD => rfl
  | prdD Y w =>
    simp only [isFree2_prdD] at h
    simp [subst2, h]
  | negD φ ih => simp [subst2, ih h]
  | andD φ ψ ih₁ ih₂ =>
    simp only [isFree2_andD, not_or] at h
    simp [subst2, ih₁ h.1, ih₂ h.2]
  | exD y φ ih => simp [subst2, ih h]
  | exD2 Y φ ih =>
    dsimp [subst2]
    split_ifs with hXY
    · rfl
    · simp [ih (fun hX ↦ h ⟨hX, hXY⟩)]

/-- Simplification rule `subst2_all` (`MSOinHOL_experiments_classic_elementary.thy`):
second-order variable substitution on a second-order universal quantifier $\forall^d_2 Y.\,\varphi$.
-/
@[simp, grind =]
theorem subst2_allD2 (Y : SoVar) (φ : Formula) (X Z : SoVar) :
    subst2 (Formula.allD2 Y φ) X Z =
      if X = Y then Formula.allD2 Y φ else Formula.allD2 Y (subst2 φ X Z) := by
  rw [Formula.allD2_def]
  dsimp [subst2]
  split_ifs <;> rfl

/-- Second-order substitutability predicate `SubstitutableForIn2`: `substitutable2 φ X Z` holds iff
$Z$ may safely replace free occurrences of $X$ in $\varphi$ without capture. -/
def substitutable2 : Formula → SoVar → SoVar → Prop
  | .atmD _ _ _, _, _ => True
  | .prdD _ _, _, _ => True
  | .negD φ, X, Z => substitutable2 φ X Z
  | .andD φ ψ, X, Z => substitutable2 φ X Z ∧ substitutable2 ψ X Z
  | .exD _ φ, X, Z => substitutable2 φ X Z
  | .exD2 Y φ, X, Z => Y = X ∨ ((¬ isFree2 X φ ∨ Y ≠ Z) ∧ substitutable2 φ X Z)

/-- Lemma `N18` (`MSOinHOL_deep_subst_lemma.thy`): a second-order variable not occurring in
$\varphi$ is substitutable for any second-order variable in $\varphi$. -/
theorem substitutable2_of_notIn2 {φ : Formula} (B : SoVar) {A : SoVar} (h : notIn2 A φ) :
    substitutable2 φ B A := by
  have hnb : ¬ isBound2 A φ := h.2
  clear h
  induction φ with
  | atmD | prdD => trivial
  | negD φ ih => exact ih hnb
  | andD φ ψ ih₁ ih₂ =>
    simp only [isBound2_andD, not_or] at hnb
    exact ⟨ih₁ hnb.1, ih₂ hnb.2⟩
  | exD y φ ih => exact ih hnb
  | exD2 Y φ ih =>
    simp only [isBound2_exD2, not_or] at hnb
    exact Or.inr ⟨Or.inr (Ne.symm hnb.1), ih hnb.2⟩

/-- Second-order `SubstitutionLemma2` (`MSOinHOL_deep_subst_lemma.thy`): if $Z$ is substitutable
for $X$ in $\varphi$, evaluating $[X \leftarrow_2 Z](\varphi)$ under assignment $G$ is equivalent
to evaluating $\varphi$ under $G\langle X \leftarrow G(Z) \rangle$. -/
theorem substitutionLemma2 {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) (X Z : SoVar)
    (hsub : substitutable2 φ X Z) :
    RelativeTruthD I domD domE g G (subst2 φ X Z) ↔
      RelativeTruthD I domD domE g (soUpdate G X (G Z)) φ := by
  induction φ generalizing g G with
  | atmD => rfl
  | prdD Y w =>
    dsimp only [subst2]
    simp only [relativeTruthD_prdD, soUpdate_apply]
    rcases eq_or_ne X Y with rfl | hXY
    · simp
    · simp [hXY, hXY.symm]
  | negD φ ih => exact not_congr (ih g G hsub)
  | andD φ ψ ih₁ ih₂ => exact and_congr (ih₁ g G hsub.1) (ih₂ g G hsub.2)
  | exD y φ ih =>
    simp only [subst2, relativeTruthD_exD]
    exact exists_congr (fun d ↦ and_congr_right (fun _ ↦ ih (foUpdate g y d) G hsub))
  | exD2 Y φ ih =>
    dsimp [subst2]
    split_ifs with hXY
    · subst hXY
      simp only [relativeTruthD_exD2]
      exact exists_congr (fun S ↦ and_congr_right (fun _ ↦ by rw [soUpdate_idem]))
    · rcases hsub with rfl | ⟨hcond, hsub'⟩
      · exact False.elim (hXY rfl)
      · simp only [relativeTruthD_exD2]
        apply exists_congr; intro S; apply and_congr_right; intro _
        rcases hcond with hnotfree | hYZ
        · rw [subst2_of_not_isFree2 Z hnotfree, soUpdate_comm G (G Z) S hXY]
          exact (so_irrelevance I domD domE g (soUpdate G Y S) (G Z) hnotfree).symm
        · rw [ih g (soUpdate G Y S) hsub', soUpdate_of_ne G S (Ne.symm hYZ),
            soUpdate_comm G S (G Z) (Ne.symm hXY)]

/-- Explicit single-binder second-order rename evaluation `rename_eval2`
(`MSOinHOL_subst_extras.thy`): if `fresh2 φ ≤ F` and `Y < F`, then evaluating
$[Y \leftarrow_2 F](\varphi)$ under $G\langle F \leftarrow S \rangle$ is equivalent to evaluating
$\varphi$ under $G\langle Y \leftarrow S \rangle$. -/
theorem rename_eval2 {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) {Y F : SoVar} (S : D → Prop)
    (hfr : fresh2 φ ≤ F) (hYF : Y < F) :
    RelativeTruthD I domD domE g (soUpdate G F S) (subst2 φ Y F) ↔
      RelativeTruthD I domD domE g (soUpdate G Y S) φ := by
  have hnotIn : notIn2 F φ := notIn2_of_fresh2_le hfr
  have hsub : substitutable2 φ Y F := substitutable2_of_notIn2 Y hnotIn
  have hFY : F ≠ Y := ne_of_gt hYF
  rw [substitutionLemma2 I domD domE g (soUpdate G F S) φ Y F hsub, soUpdate_same,
    soUpdate_comm G S S hFY]
  exact so_irrelevance I domD domE g (soUpdate G Y S) S hnotIn.1

/-! ## 3. Second-order alphabetic renaming and safe substitution (`N17`, `N20`--`N22`, `N27`--`N29`)
-/

/-- Second-order alphabetic renaming `ren_for_subst2` (`MSOinHOL_deep_subst_lemma.thy`): renames
bound occurrences of $Z$ that would capture a free $X$ to `max (fresh2 φ) (Z + 1)`. -/
def renForSubst2 (X Z : SoVar) : Formula → Formula
  | .atmD r u v => .atmD r u v
  | .prdD Y w => .prdD Y w
  | .negD φ => .negD (renForSubst2 X Z φ)
  | .andD φ ψ => .andD (renForSubst2 X Z φ) (renForSubst2 X Z ψ)
  | .exD y φ => .exD y (renForSubst2 X Z φ)
  | .exD2 Y φ =>
    if Y = Z ∧ isFree2 X φ then
      let F := max (fresh2 φ) (Z + 1)
      let φ' := subst2 φ Y F
      .exD2 F (renForSubst2 X Z φ')
    else
      .exD2 Y (renForSubst2 X Z φ)
termination_by φ => φ.size
decreasing_by
  all_goals
    simp only [Formula.size_negD, Formula.size_andD, Formula.size_exD, Formula.size_exD2,
      size_subst2]
    omega

@[simp, grind =]
theorem renForSubst2_atmD (X Z : SoVar) (r : RelSym) (u v : FoVar) :
    renForSubst2 X Z (.atmD r u v) = .atmD r u v := by
  rw [renForSubst2]

@[simp, grind =]
theorem renForSubst2_prdD (X Z : SoVar) (Y : SoVar) (w : FoVar) :
    renForSubst2 X Z (.prdD Y w) = .prdD Y w := by
  rw [renForSubst2]

@[simp, grind =]
theorem renForSubst2_negD (X Z : SoVar) (φ : Formula) :
    renForSubst2 X Z (.negD φ) = .negD (renForSubst2 X Z φ) := by
  rw [renForSubst2]

@[simp, grind =]
theorem renForSubst2_andD (X Z : SoVar) (φ ψ : Formula) :
    renForSubst2 X Z (.andD φ ψ) = .andD (renForSubst2 X Z φ) (renForSubst2 X Z ψ) := by
  rw [renForSubst2]

@[simp, grind =]
theorem renForSubst2_exD (X Z : SoVar) (y : FoVar) (φ : Formula) :
    renForSubst2 X Z (.exD y φ) = .exD y (renForSubst2 X Z φ) := by
  rw [renForSubst2]

theorem renForSubst2_exD2 (X Z Y : SoVar) (φ : Formula) :
    renForSubst2 X Z (.exD2 Y φ) =
      if Y = Z ∧ isFree2 X φ then
        let F := max (fresh2 φ) (Z + 1)
        .exD2 F (renForSubst2 X Z (subst2 φ Y F))
      else
        .exD2 Y (renForSubst2 X Z φ) := by
  rw [renForSubst2]

/-- Second-order alphabetic renaming commutes transparently with first-order universal
quantification. -/
@[simp, grind =]
theorem renForSubst2_allD (X Z : SoVar) (y : FoVar) (φ : Formula) :
    renForSubst2 X Z (Formula.allD y φ) = Formula.allD y (renForSubst2 X Z φ) := by
  simp [Formula.allD_def]

/-- Simplification rule `ren_for_subst2_simp_All` (`MSOinHOL_experiments_classic_elementary.thy`):
action of `renForSubst2` on a second-order universal quantifier $\forall^d_2 Y.\,\varphi$. -/
theorem renForSubst2_allD2 (X Z Y : SoVar) (φ : Formula) :
    renForSubst2 X Z (Formula.allD2 Y φ) =
      if Y = Z ∧ isFree2 X φ then
        let F := max (fresh2 φ) (Z + 1)
        Formula.allD2 F (renForSubst2 X Z (subst2 φ Y F))
      else
        Formula.allD2 Y (renForSubst2 X Z φ) := by
  rw [Formula.allD2_def, renForSubst2_negD, renForSubst2_exD2]
  simp only [isFree2_negD, fresh2_negD]
  split_ifs with h
  · simp [Formula.allD2_def, subst2]
  · simp [Formula.allD2_def]

/-- Lemma `N17` (`MSOinHOL_deep_subst_lemma.thy`): second-order alphabetic renaming preserves
formula size. -/
@[simp, grind =]
theorem size_renForSubst2 (X Z : SoVar) (φ : Formula) :
    (renForSubst2 X Z φ).size = φ.size := by
  refine Formula.qInduct
    (P := fun φ ↦ ∀ X Z, (renForSubst2 X Z φ).size = φ.size)
    (fun r u v X Z ↦ by simp)
    (fun Y w X Z ↦ by simp)
    (fun ψ ih X Z ↦ by simp [ih])
    (fun ψ₁ ψ₂ ih₁ ih₂ X Z ↦ by simp [ih₁, ih₂])
    (fun y ψ ih X Z ↦ by simp [ih ψ le_rfl])
    (fun Y ψ ih X Z ↦ ?_)
    φ X Z
  rw [renForSubst2_exD2]
  split_ifs with h
  · dsimp only
    rw [Formula.size_exD2, ih (subst2 ψ Y (max (fresh2 ψ) (Z + 1))) (by simp), size_subst2,
      Formula.size_exD2]
  · rw [Formula.size_exD2, ih ψ le_rfl, Formula.size_exD2]

/-- Lemma `N20` (`MSOinHOL_deep_subst_lemma.thy`): second-order alphabetic renaming for
$X \leftarrow_2 Z$ preserves freeness of $X$. -/
@[simp, grind =]
theorem isFree2_renForSubst2 (X Z : SoVar) (φ : Formula) :
    isFree2 X (renForSubst2 X Z φ) ↔ isFree2 X φ := by
  refine Formula.qInduct
    (P := fun φ ↦ isFree2 X (renForSubst2 X Z φ) ↔ isFree2 X φ)
    (fun r u v ↦ by simp)
    (fun Y w ↦ by simp)
    (fun ψ ih ↦ by simp [ih])
    (fun ψ₁ ψ₂ ih₁ ih₂ ↦ by simp [ih₁, ih₂])
    (fun y ψ ih ↦ by simp [ih ψ le_rfl])
    (fun Y ψ ih ↦ ?_)
    φ
  rw [renForSubst2_exD2]
  split_ifs with h
  · rcases h with ⟨rfl, hfree⟩
    set F := max (fresh2 ψ) (Y + 1)
    have hlt : X < F := lt_of_lt_of_le (lt_fresh2_of_isFree2 hfree) (le_max_left _ _)
    have hXF : X ≠ F := ne_of_lt hlt
    have hYF : Y ≠ F := ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self Y) (le_max_right _ _))
    simp only [isFree2_exD2, ih (subst2 ψ Y F) (by simp)]
    by_cases hXY : X = Y
    · subst hXY
      simp [not_isFree2_subst2_of_ne ψ hYF]
    · simp [hXF, hXY, hfree, isFree2_subst2_of_ne_left F hfree (Ne.symm hXY)]
  · simp [ih ψ le_rfl]

/-- Lemma `N21` (`MSOinHOL_deep_subst_lemma.thy`): second-order alphabetic renaming preserves
relative truth. -/
theorem renForSubst2_eval {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (X Z : SoVar) (φ : Formula) :
    RelativeTruthD I domD domE g G (renForSubst2 X Z φ) ↔
      RelativeTruthD I domD domE g G φ := by
  refine Formula.qInduct
    (P := fun φ ↦ ∀ g G, RelativeTruthD I domD domE g G (renForSubst2 X Z φ) ↔
      RelativeTruthD I domD domE g G φ)
    (fun r u v g G ↦ by simp)
    (fun Y w g G ↦ by simp)
    (fun ψ ih g G ↦ by simp [ih g G])
    (fun ψ₁ ψ₂ ih₁ ih₂ g G ↦ by simp [ih₁ g G, ih₂ g G])
    (fun y ψ ih g G ↦ ?_)
    (fun Y ψ ih g G ↦ ?_)
    φ g G
  · simp only [renForSubst2_exD, relativeTruthD_exD]
    exact exists_congr (fun d ↦ and_congr_right (fun _ ↦ ih ψ le_rfl (foUpdate g y d) G))
  · rw [renForSubst2_exD2]
    split_ifs with h
    · rcases h with ⟨rfl, _⟩
      set F := max (fresh2 ψ) (Y + 1)
      simp only [relativeTruthD_exD2]
      apply exists_congr; intro S; apply and_congr_right; intro _
      rw [ih (subst2 ψ Y F) (by simp) g (soUpdate G F S)]
      exact rename_eval2 I domD domE g G ψ S (le_max_left _ _)
        (lt_of_lt_of_le (Nat.lt_succ_self Y) (le_max_right _ _))
    · simp only [relativeTruthD_exD2]
      exact exists_congr (fun S ↦ and_congr_right (fun _ ↦ ih ψ le_rfl g (soUpdate G Y S)))

/-- Lemma `N22` (`MSOinHOL_deep_subst_lemma.thy`): `renForSubst2 X Z φ` makes $Z$ unconditionally
substitutable for $X$. -/
theorem substitutable2_renForSubst2 (X Z : SoVar) (φ : Formula) :
    substitutable2 (renForSubst2 X Z φ) X Z := by
  refine Formula.qInduct
    (P := fun φ ↦ substitutable2 (renForSubst2 X Z φ) X Z)
    (fun _ _ _ ↦ by simp [substitutable2])
    (fun _ _ ↦ by simp [substitutable2])
    (fun _ ih ↦ by simp [substitutable2, ih])
    (fun _ _ ih₁ ih₂ ↦ by simp [substitutable2, ih₁, ih₂])
    (fun _ ψ ih ↦ by simp [substitutable2, ih ψ le_rfl])
    (fun Y ψ ih ↦ ?_)
    φ
  rw [renForSubst2_exD2]
  split_ifs with h
  · rcases h with ⟨rfl, _⟩
    set F := max (fresh2 ψ) (Y + 1)
    have hFY : F ≠ Y := ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self Y) (le_max_right _ _))
    exact Or.inr ⟨Or.inr hFY, ih (subst2 ψ Y F) (by simp)⟩
  · refine Or.inr ⟨?_, ih ψ le_rfl⟩
    by_cases hYZ : Y = Z
    · left
      rw [isFree2_renForSubst2]
      exact fun hfree ↦ h ⟨hYZ, hfree⟩
    · exact Or.inr hYZ

/-- Capture-avoiding second-order safe substitution $[X \leftarrow_{r2} Z](\varphi)$
(`ren_subst2`), defined by composing alphabetic renaming `renForSubst2` with `subst2`. -/
def renSubst2 (φ : Formula) (X Z : SoVar) : Formula :=
  subst2 (renForSubst2 X Z φ) X Z

theorem renSubst2_def (φ : Formula) (X Z : SoVar) :
    renSubst2 φ X Z = subst2 (renForSubst2 X Z φ) X Z := rfl

/-- Lemma `N28` (`MSOinHOL_deep_subst_lemma.thy`): second-order safe substitution preserves formula
size. -/
@[simp, grind =]
theorem size_renSubst2 (φ : Formula) (X Z : SoVar) :
    (renSubst2 φ X Z).size = φ.size := by
  simp [renSubst2]

@[simp, grind =]
theorem renSubst2_atmD (r : RelSym) (u v : FoVar) (X Z : SoVar) :
    renSubst2 (.atmD r u v) X Z = .atmD r u v := by
  simp [renSubst2, subst2]

@[simp, grind =]
theorem renSubst2_prdD (Y : SoVar) (w : FoVar) (X Z : SoVar) :
    renSubst2 (.prdD Y w) X Z = .prdD (if X = Y then Z else Y) w := by
  simp [renSubst2, subst2]

@[simp, grind =]
theorem renSubst2_negD (φ : Formula) (X Z : SoVar) :
    renSubst2 (.negD φ) X Z = .negD (renSubst2 φ X Z) := by
  simp [renSubst2, subst2]

@[simp, grind =]
theorem renSubst2_andD (φ ψ : Formula) (X Z : SoVar) :
    renSubst2 (.andD φ ψ) X Z = .andD (renSubst2 φ X Z) (renSubst2 ψ X Z) := by
  simp [renSubst2, subst2]

@[simp, grind =]
theorem renSubst2_orD (φ ψ : Formula) (X Z : SoVar) :
    renSubst2 (Formula.orD φ ψ) X Z = Formula.orD (renSubst2 φ X Z) (renSubst2 ψ X Z) := by
  simp [Formula.orD_def]

@[simp, grind =]
theorem renSubst2_impD (φ ψ : Formula) (X Z : SoVar) :
    renSubst2 (Formula.impD φ ψ) X Z = Formula.impD (renSubst2 φ X Z) (renSubst2 ψ X Z) := by
  simp [Formula.impD_def]

@[simp, grind =]
theorem renSubst2_iffD (φ ψ : Formula) (X Z : SoVar) :
    renSubst2 (Formula.iffD φ ψ) X Z = Formula.iffD (renSubst2 φ X Z) (renSubst2 ψ X Z) := by
  simp [Formula.iffD_def]

@[simp, grind =]
theorem renSubst2_exD (y : FoVar) (φ : Formula) (X Z : SoVar) :
    renSubst2 (.exD y φ) X Z = .exD y (renSubst2 φ X Z) := by
  simp [renSubst2, subst2]

@[simp, grind =]
theorem renSubst2_allD (y : FoVar) (φ : Formula) (X Z : SoVar) :
    renSubst2 (Formula.allD y φ) X Z = Formula.allD y (renSubst2 φ X Z) := by
  simp [Formula.allD_def]

/-- Safe-substitution evaluation lemma `N27` (`MSOinHOL_deep_subst_lemma.thy`): capture-avoiding
second-order substitution $[X \leftarrow_{r2} Z](\varphi)$ unconditionally commutes with assignment
update $G\langle X \leftarrow G(Z) \rangle$. -/
@[simp, grind =]
theorem renSubst2_eval {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (φ : Formula) (X Z : SoVar) :
    RelativeTruthD I domD domE g G (renSubst2 φ X Z) ↔
      RelativeTruthD I domD domE g (soUpdate G X (G Z)) φ := by
  rw [renSubst2_def,
    substitutionLemma2 I domD domE g G (renForSubst2 X Z φ) X Z
      (substitutable2_renForSubst2 X Z φ)]
  exact renForSubst2_eval I domD domE g (soUpdate G X (G Z)) X Z φ

/-- Surjective-range second-order existential equation `N29` (`MSOinHOL_deep_subst_lemma.thy`):
when $G$ surjects onto `domE` (`OntoPred G domE`), a deep second-order existential
$\exists^d_2 X.\,\varphi$ is equivalent to an existential over variable symbols $Z \in V_2$ via
safe substitution. -/
theorem exD2_onto_iff {D : Type u} (I : Interp D) (domD : FoDom D) {domE : SoDom D}
    (g : FoAssign D) {G : SoAssign D} (X : SoVar) (φ : Formula) (hG : OntoPred G domE) :
    RelativeTruthD I domD domE g G (.exD2 X φ) ↔
      ∃ Z : SoVar, RelativeTruthD I domD domE g G (renSubst2 φ X Z) := by
  rw [hG]
  simp only [relativeTruthD_exD2, rangePred_apply, renSubst2_eval]
  exact ⟨fun ⟨_, ⟨Z, rfl⟩, hφ⟩ ↦ ⟨Z, hφ⟩, fun ⟨Z, hφ⟩ ↦ ⟨G Z, ⟨Z, rfl⟩, hφ⟩⟩

/-- Range-domain specialization of `N29`. -/
theorem exD2_range_iff {D : Type u} (I : Interp D) (domD : FoDom D)
    (g : FoAssign D) (G : SoAssign D) (X : SoVar) (φ : Formula) :
    RelativeTruthD I domD (RangePred G) g G (.exD2 X φ) ↔
      ∃ Z : SoVar, RelativeTruthD I domD (RangePred G) g G (renSubst2 φ X Z) :=
  exD2_onto_iff I domD g X φ (ontoPred_rangePred G)

/-! ## 4. Two-sorted coincidence lemma (`coincidence`) -/

/-- Two-sorted coincidence lemma (`coincidence` in `MSOinHOL_lowenheim_skolem_lemmas.thy`,
generalizing `L12` and `N12`): if $g, g'$ agree on all first-order variables free in $\varphi$ and
$G, G'$ agree on all second-order variables free in $\varphi$, then $\varphi$ has the same truth
value under $(g, G)$ and $(g', G')$. -/
theorem coincidence {D : Type u} (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    {g g' : FoAssign D} {G G' : SoAssign D} {φ : Formula}
    (hg : ∀ x, isFree x φ → g x = g' x)
    (hG : ∀ X, isFree2 X φ → G X = G' X) :
    RelativeTruthD I domD domE g G φ ↔ RelativeTruthD I domD domE g' G' φ := by
  induction φ generalizing g g' G G' with
  | atmD r u v => simp [hg u (Or.inl rfl), hg v (Or.inr rfl)]
  | prdD X u => simp [hG X rfl, hg u rfl]
  | negD φ ih => exact not_congr (ih hg hG)
  | andD φ ψ ih₁ ih₂ =>
    exact and_congr
      (ih₁ (fun x hx ↦ hg x (Or.inl hx)) (fun X hX ↦ hG X (Or.inl hX)))
      (ih₂ (fun x hx ↦ hg x (Or.inr hx)) (fun X hX ↦ hG X (Or.inr hX)))
  | exD y φ ih =>
    simp only [relativeTruthD_exD]
    apply exists_congr; intro d; apply and_congr_right; intro _
    refine ih (fun x hx ↦ ?_) (fun X hX ↦ hG X hX)
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, hg x ⟨hx, hxy⟩]
  | exD2 Y φ ih =>
    simp only [relativeTruthD_exD2]
    apply exists_congr; intro S; apply and_congr_right; intro _
    refine ih (fun x hx ↦ hg x hx) (fun X hX ↦ ?_)
    by_cases hXY : X = Y
    · subst hXY; simp
    · simp [hXY, hG X ⟨hX, hXY⟩]

end Papers.arxiv_2609_07345
end
